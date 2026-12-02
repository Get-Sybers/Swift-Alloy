/* macro-micro.als: the static rules of the macro-micro model (principles 0.3.0) in Alloy 6, under the names of the
   Z3 and Swift versions; life-of-a-finding.als holds P28. README.md says how it differs from them. */
module macro_micro

open util/integer
open util/ordering[Level] as lv
open util/ordering[UnitScale] as us
open util/ordering[EventScale] as es

/* ===================================================================================================================
   Signatures
   =================================================================================================================== */

abstract sig Maker {}
one sig Writer, Engine extends Maker {}

abstract sig Source {}
one sig SrcWriter, SrcParatext, SrcText, SrcInferred extends Source {}

abstract sig Standing {}
one sig Active, Contested, Feigned, Former, Defected extends Standing {}
abstract sig Hold {}
one sig Owned, Projected extends Hold {}
abstract sig Strength {}
one sig Core, Ordinary, Marginal extends Strength {}
abstract sig Route {}
one sig Birth, Upbringing, Oath, ByPlace, Label extends Route {}
abstract sig Presence {}
one sig Physical, Mobile, Virtual extends Presence {}
abstract sig Attachment {}
one sig Structural, Affiliated extends Attachment {}
abstract sig Product {}
one sig MakesMember, MakesDenies, MakesResides, MakesTakes, MakesTrait, MakesName extends Product {}
abstract sig Face {}
one sig Inward, Outward, NoFace extends Face {}
abstract sig Scope {}
one sig MemberScope, GroupScope extends Scope {}
abstract sig Kind {}
one sig ValueKind, ExpressionKind, DisagreementKind extends Kind {}
abstract sig CandType {}
one sig CandCulture, CandFaction, CandGroup extends CandType {}

sig Level {}        // realm, region, settlement, district, street, site, room (util/ordering)
sig UnitScale {}    // alliance, organisation, division, unit
sig EventScale {}   // period, event, scene
sig Statement {}    // a value a trait or an override can state
sig Name {}         // the name a key is known by
sig Referent {}     // the thing in the story a candidate stands for

fun Period: EventScale { es/first }
fun Scene: EventScale { es/last }

/* Everything the writer or the engine makes. */
abstract sig Obj {
  madeBy: one Maker,
  source: one Source
}

/* ---- entries of the world: the writer's ---------------------------------------------------------------------------- */
abstract sig Entry extends Obj {
  analytic: lone Analytic,        // analytic_source_ref
  adoptedFrom: lone Candidate     // claim_ref: the candidate the entry was adopted from
}

one sig World extends Entry {
  defaults: Key -> lone Statement
}

abstract sig Group extends Entry {
  parent: lone Group,
  routes: set Route,                       // entered_by
  homes: set Place,
  declares: Key -> lone Statement,         // traits the group owns
  excludes: set Key,
  declSource: Key -> lone Source,          // property_sources, by key
  declAnalytic: Key -> lone Analytic,
  declClaim: Key -> lone Claim,
  ownMark: set Key                         // fields the writer marks as their own after adopting a claim
}
sig Culture extends Group {}
sig Faction extends Group {
  scale: one UnitScale,
  attachment: lone Attachment
}
sig Family in Faction {}

sig Place extends Entry {
  within: lone Place,
  level: one Level,
  presence: one Presence
}

sig Character extends Entry {
  bornIn: lone Place,
  replaces: Key -> lone Statement,         // trait_overrides: replace
  negates: set Key                         // trait_overrides: negate
}

sig Timeline extends Entry {}

sig PlotEvent extends Entry {
  timeline: one Timeline,
  escale: one EventScale,
  parentEvent: lone PlotEvent,
  chronology: one Int
}

sig Lexicon extends Entry {
  owner: one (World + Group + Place),
  extendsLex: lone Lexicon
}

/* ---- keys ------------------------------------------------------------------------------------------------------- */
sig Key {
  kind: one Kind,
  scope: one Scope,
  face: one Face,
  name: one Name
}

/* ---- analytics: the engine's ------------------------------------------------------------------------------------ */
abstract sig Analytic extends Obj {
  dependsOn: set Analytic,
  produces: set Product
}
sig Run { cases: one Int, fires: one Int }
sig Lift { observed: one Int, baseline: one Int, minLift: one Int }
sig Signal extends Analytic {
  latestRun: lone Run,                 // the latest control run; none means untested
  minCases: one Int,
  allowed: one Int,              // max_control_rate x cases, worked out
  lift: lone Lift
}
sig Derivation extends Analytic {}

/* ---- findings: the engine's ------------------------------------------------------------------------------------- */
sig Claim extends Obj {
  subject: one Group,
  ckey: one Key,
  cvalue: one Statement,
  canalytic: one Analytic
}
sig Candidate extends Obj {
  ctype: one CandType,
  referent: one Referent,
  canalyticC: one Analytic
}
/* Static record of what has been withdrawn; the dynamic life of a finding is at the end of the file. */
sig RevokedObj in Obj {}

/* ---- links: one signature per kind ---------------------------------------------------------------------------- */
abstract sig Link extends Obj {
  lanalytic: lone Analytic,
  adopts: lone Link,                // the link's claim reference: the engine's link this one adopts
  sinceEvent: lone PlotEvent,
  untilEvent: lone PlotEvent
}
sig MemberOf extends Link {
  from: one Character,
  to: one (Group + Candidate),
  route: lone Route,
  standing: one Standing,
  hold: one Hold,
  strength: one Strength
}
sig Denies extends Link {
  dfrom: one Character,
  dto: one (Group + Candidate)
}
sig ResidesIn extends Link {
  rfrom: one Character,
  rto: one Place
}
sig TakesPartIn extends Link {
  tfrom: one Character,
  tto: one PlotEvent
}
sig ParentOf extends Link {
  pfrom: one Character,             // the parent
  pto: one Character                // the child
}
sig SplinterOf extends Link {
  sfrom: one Group,                 // the group that broke away
  sto: one Group,                   // the group it left
  inherits: set Key                 // the keys it carries
}

/* The two views the source check compares. */
abstract sig View { objs: set Obj, srcs: set Source }
one sig Full, OwnWord extends View {}

/* ===================================================================================================================
   Facts, by principle
   =================================================================================================================== */

fact Scales { #Level = 7 and #UnitScale = 4 and #EventScale = 3 }

fact Views {
  Full.objs = Obj and Full.srcs = Source
  OwnWord.srcs = SrcWriter + SrcParatext
  // the analytics and their runs stay, so the gates read the same; everything else is kept by its own source
  OwnWord.objs = Analytic + { o: Obj | o.source in OwnWord.srcs }
}

// P1, P5: stated relations are the fields above; worked-out values (usable, inherited traits, ancestry, answers) are the
// functions below. No field holds a derived value.

fact P2_unique_keys { all disj k1, k2: Key | k1.name != k2.name }

fact P6_kind_fixes_scope_face {
  all k: Key | {
    k.scope = (k.kind = DisagreementKind => GroupScope else MemberScope)
    k.face = (k.kind = ValueKind => Inward else k.kind = ExpressionKind => Outward else NoFace)
  }
}

// P3: typed ends. Only the engine's links point at a candidate.
fact P3_typed_ends {
  all m: MemberOf | m.to in Candidate => m.madeBy = Engine
  all d: Denies | d.dto in Candidate => d.madeBy = Engine
  all t: TakesPartIn | t.tto.escale != Period
}

// P8: hierarchies. Parents are of the same kind, strictly coarser, and (for plot-events) one scale up on one timeline.
fact P8_group_parent_is_same_kind {
  all g: Group | some g.parent => (g in Culture iff g.parent in Culture)
}
fact P8_faction_strictly_larger {
  all f: Faction | some f.parent => us/lt[(f.parent & Faction).scale, f.scale]
}
fact P8_culture_no_circle { no c: Culture | c in c.^parent }
fact P8_place_strictly_finer { all p: Place | some p.within => lv/lt[p.within.level, p.level] }
fact P8_event_one_scale_up_same_timeline {
  all e: PlotEvent | {
    e.escale = Period => no e.parentEvent
    else { one e.parentEvent
           e.parentEvent.escale = e.escale.(es/prev)
           e.parentEvent.timeline = e.timeline }
  }
}
fact P8_lexicon_extends { all l: Lexicon | some l.extendsLex => owner_above[l.extendsLex.owner, l.owner] and l not in l.^extendsLex }
fact P8_dependencies_are_acyclic { no a: Analytic | a in a.^dependsOn }
fact P8_parentage_no_circle { no c: Character | c in c.^((~pto).pfrom) }   // ParentOf as a relation on characters
fact ADDED_walk_terminates {                 // not in the principles: keeps the walk finite (see README.md)
  no g: Group | g in g.^(parent + { x, y: Group | some sp: SplinterOf | sp.sfrom = x and sp.sto = y })
}
fact P26_chronology_once_among_siblings {
  all disj e1, e2: PlotEvent | (e1.timeline = e2.timeline and e1.escale = e2.escale and e1.parentEvent = e2.parentEvent)
                                => e1.chronology != e2.chronology
  all e: PlotEvent | e.chronology >= 1
}

// P9: an affiliate takes nothing from above; a splinter carries only the keys it lists, from a group it is not part of.
fact P9_affiliate_needs_a_parent { all f: Faction | f.attachment = Affiliated => some f.parent }
fact P9_attachment_only_with_a_parent { all f: Faction | some f.attachment iff some f.parent }
fact P9_splinter {
  all sp: SplinterOf | {
    sp.sfrom != sp.sto
    sp.sto not in sp.sfrom.^parent                        // not a part of what it left
    all k: sp.inherits | k in gives[sp.sto]               // only keys that group has
  }
  all disj s1, s2: SplinterOf | s1.sfrom != s2.sfrom      // one splinter source per group
}
fact P9_exclusions {
  all g: Group, k: g.excludes | {
    no g.declares[k]
    some g.parent and not (g in Faction and g.attachment = Affiliated)
    k in gives[g.parent]                                  // only keys the parent gives
  }
}

// P10: places nest by scale; a mobile place has no parent; a virtual place sits only in a virtual one, a physical never.
fact P10_places {
  all p: Place | {
    p.presence = Mobile => no p.within
    p.presence = Virtual => (no p.within or p.within.presence = Virtual)
    p.presence != Virtual => (no p.within or p.within.presence != Virtual)
  }
}

// P7: a culture is entered by birth or upbringing; a faction by those alone only if it is a family.
fact P7_routes {
  all c: Culture | some c.routes & (Birth + Upbringing)
  all f: Faction | f not in Family => some f.routes & (Oath + ByPlace)
  all g: Group | some g.routes
}

// P11, P26: links. A label route only on a projected hold; a route the group admits; former and defected say when
// they ended; since before until on one timeline; parts are taken in events or scenes.
fact P11_member {
  all m: MemberOf | {
    m.route = Label => m.hold = Projected
    (some m.route and m.route != Label and m.to in Group) => m.route in m.to.routes
    m.standing in Former + Defected => some m.untilEvent
  }
}
fact P26_since_before_until {
  all l: Link | {
    (l in MemberOf + Denies + ResidesIn) or (no l.sinceEvent and no l.untilEvent)
    (some l.sinceEvent and some l.untilEvent) => (l.sinceEvent.timeline = l.untilEvent.timeline and earlier[l.sinceEvent, l.untilEvent])
  }
}

// P17: every value has a source; a value from the text or inferred names its analytic; the analytic credited must
// produce what it is credited with and be of the right kind.
fact P17_entry_sources {
  all e: Entry | {
    e.source = SrcWriter => (no e.analytic and no e.adoptedFrom)
    e.source = SrcText => (some e.analytic and some e.adoptedFrom)
    e.source in SrcInferred => no e.adoptedFrom
    some e.analytic => (e.analytic in Signal and MakesName in e.analytic.produces)
  }
}
fact P17_values {
  all g: Group, k: Key | {
    some g.declares[k] => one g.declSource[k] else (no g.declSource[k] and no g.declAnalytic[k] and no g.declClaim[k])
    g.declSource[k] = SrcWriter => (no g.declAnalytic[k] and no g.declClaim[k])
    g.declSource[k] = SrcText => (some g.declAnalytic[k] and some g.declClaim[k])
    g.declSource[k] = SrcInferred => some g.declAnalytic[k]
    some g.declAnalytic[k] => MakesTrait in g.declAnalytic[k].produces
    g.declSource[k] = SrcInferred => g.declAnalytic[k] in Derivation
    g.declSource[k] in SrcText + SrcParatext => g.declAnalytic[k] in Signal
  }
}
fact P17_links {
  all l: MemberOf + Denies + ResidesIn + TakesPartIn | {
    l.madeBy = Engine => {
      l.source != SrcWriter
      one l.lanalytic
      no l.adopts
      linkProduct[l] in l.lanalytic.produces
      l.source = SrcInferred => l.lanalytic in Derivation else l.lanalytic in Signal
    }
    l.madeBy = Writer => l.source != SrcInferred
    l.source = SrcWriter => (no l.lanalytic and no l.adopts)
    (l.madeBy = Writer and l.source = SrcText) => (some l.adopts and some l.lanalytic)
  }
  all l: ParentOf + SplinterOf | l.madeBy = Writer and l.source in SrcWriter + SrcParatext and no l.lanalytic and no l.adopts
}

// P18, P23: a signal is usable when its latest run has enough cases, fires at or under its cap, and (where a lift is
// set) beats its baseline by it; a derivation is usable when all it depends on is. That is the function Usable below,
// so there is no field to disagree with it. A derivation has no controls (no run, no lift: the signatures give none).
fact P23_gate_parameters {
  all s: Signal | some s.latestRun => s.latestRun.fires <= s.latestRun.cases
  all s: Signal | s.allowed >= 0 and s.allowed <= s.minCases + 3
}

// P19: entries are the writer's; findings and analytics are the engine's.
fact P19_entries_by_writer { all e: Entry | e.madeBy = Writer }
fact P19_findings_by_engine { all a: Analytic + Claim + Candidate | a.madeBy = Engine }

// P20: adoption names the finding, keeps its source and analytic, and equals it except for fields marked as the writer's own;
// a finding is adopted at most once.
fact P20_adopt_claim {
  all g: Group, k: Key | some g.declClaim[k] => {
    g.declClaim[k].subject = g
    g.declClaim[k].ckey = k
    g.declClaim[k].source = g.declSource[k]
    g.declClaim[k].canalytic = g.declAnalytic[k]
    (k in g.ownMark or g.declClaim[k].cvalue = g.declares[k])
  }
  all c: Claim | lone { g: Group, k: Key | k -> c in g.declClaim }
}
fact P20_adopt_candidate {
  all g: Group | some g.adoptedFrom => {
    g.source = g.adoptedFrom.source
    g.analytic = g.adoptedFrom.canalyticC
    (g in Culture => g.adoptedFrom.ctype in CandCulture + CandGroup)
    (g in Faction => g.adoptedFrom.ctype in CandFaction + CandGroup)
  }
  all c: Candidate | lone adoptedFrom.c
}
fact P20_adopt_link {
  all l: Link | some l.adopts => {
    l.madeBy = Writer and l.source = SrcText
    l.adopts.madeBy = Engine and l.adopts.lanalytic = l.lanalytic
    sameEnds[l, l.adopts]
  }
  all l: Link | lone adopts.l
}

// P22: failing findings count nowhere. This is part of the resolver (stands), not a stored flag: the resolver skips a
// link whose analytic is not usable even when it has not been revoked.

/* ===================================================================================================================
   The resolver, as functions
   =================================================================================================================== */

/* ---- helpers --------------------------------------------------------------------------------------------------- */
fun linkProduct[l: Link]: Product {
  l in MemberOf => MakesMember else l in Denies => MakesDenies else l in ResidesIn => MakesResides else MakesTakes
}
pred sameEnds[a, b: Link] {
  (a in MemberOf and b in MemberOf) => (a.from = b.from and target[Full, a] = target[Full, b])
  (a in Denies and b in Denies) => (a.dfrom = b.dfrom and target[Full, a] = target[Full, b])
  (a in ResidesIn and b in ResidesIn) => (a.rfrom = b.rfrom and a.rto = b.rto)
  (a in TakesPartIn and b in TakesPartIn) => (a.tfrom = b.tfrom and a.tto = b.tto)
  (a in MemberOf + Denies + ResidesIn + TakesPartIn) iff (b in MemberOf + Denies + ResidesIn + TakesPartIn)
}
pred owner_above[up, low: (World + Group + Place)] {
  (up in World and low not in World)
  or (up in Group and low in Group and up in low.^(tparent[Full]))
  or (up in Place and low in Place and up in low.^within)
}

/* ---- analytics: usable (P18, P23) ------------------------------------------------------------------------------ */
pred gateOK[a: Analytic] {
  a in Derivation or (a in Signal and some a.latestRun and a.latestRun.cases >= a.minCases and a.latestRun.fires <= a.allowed and
                      (no a.lift or minus[a.lift.observed, a.lift.baseline] >= a.lift.minLift))
}
fun Usable: set Analytic { { a: Analytic | all b: a + a.^dependsOn | gateOK[b] } }

/* ---- what stands in a view (P20, P22) --------------------------------------------------------------------------- */
fun target[v: View, l: Link]: lone Group {
  let t = (l in MemberOf => l.to else l in Denies => l.dto else none) |
    (t & Group & v.objs) + { g: Group | g in v.objs and g.adoptedFrom = t & Candidate }
}
pred stands[v: View, l: Link] {
  l in v.objs
  l not in RevokedObj
  no adopts.l                                      // adopted: the writer's own link stands in its place
  (l in MemberOf + Denies) => some target[v, l]     // not waiting on a candidate the writer has not adopted
  l.madeBy = Engine => (some l.lanalytic and l.lanalytic in Usable)   // the gate
}

/* ---- groups: what a group gives and the walk up (P9) -------------------------------------------------------------- */
fun tparent[v: View]: Group -> Group {
  { g, p: Group | g in v.objs and p in v.objs and p = g.parent and (g in Culture or g.attachment = Structural) }
}
fun next[v: View, k: Key]: Group -> Group {
  tparent[v] + ((Group - tparent[v].Group) <: { g, s: Group | some sp: SplinterOf | stands[v, sp] and sp.sfrom = g and sp.sto = s and k in sp.inherits })
}
fun decl[v: View, g: Group, k: Key]: lone Statement {
  (g in v.objs and g.declSource[k] in v.srcs) => g.declares[k] else none
}
/* What a group gives: a key declared at it or at a group the walk reaches, not excluded on the way up. */
fun gives[g: Group]: set Key {
  { k: Key | some h: g.*(next[Full, k]) | some decl[Full, h, k] and
             (all x: g.*(next[Full, k]) | h in x.^(next[Full, k]) => k not in x.excludes) }
}
fun stops[v: View, k: Key]: set Group { { g: Group | g in v.objs and (some decl[v, g, k] or k in g.excludes) } }
fun firstStop[v: View, g: Group, k: Key]: lone Group {
  { h: Group | h in g.*(next[v, k]) and h in stops[v, k] and no s: stops[v, k] | s in g.*(next[v, k]) and h in s.^(next[v, k]) }
}
pred isValue[v: View, g: Group, k: Key] { some firstStop[v, g, k] and some decl[v, firstStop[v, g, k], k] }
fun stmt[v: View, g: Group, k: Key]: lone Statement { decl[v, firstStop[v, g, k], k] }

/* ---- passes (P12) ----------------------------------------------------------------------------------------------- */
pred passes[m: MemberOf, k: Key] {
  k.scope = MemberScope
  m.hold = Owned
  (m.standing != Feigned or k.face = Outward)
}

/* ---- story time (P26, P27) -------------------------------------------------------------------------------------- */
fun c0[e: PlotEvent]: Int { e.escale = Period => e.chronology else e.escale = Period.(es/next) => e.parentEvent.chronology else e.parentEvent.parentEvent.chronology }
fun c1[e: PlotEvent]: Int { e.escale = Period => 0 else e.escale = Period.(es/next) => e.chronology else e.parentEvent.chronology }
fun c2[e: PlotEvent]: Int { e.escale = Scene => e.chronology else 0 }
pred earlier[a, b: PlotEvent] {
  c0[a] < c0[b] or (c0[a] = c0[b] and (c1[a] < c1[b] or (c1[a] = c1[b] and c2[a] < c2[b])))
}
/* In effect at a point: since (inclusive) to until (exclusive), on one timeline. No point means the end of the story. */
pred inEffect[l: Link, t: lone PlotEvent] {
  no t => no l.untilEvent
  else {
    all r: l.sinceEvent + l.untilEvent | r.timeline = t.timeline          // the other timeline: it can't be placed, so it isn't in effect
    some l.sinceEvent => not earlier[t, l.sinceEvent]
    some l.untilEvent => earlier[t, l.untilEvent]
  }
}
pred placeable[l: Link, t: PlotEvent] { all r: l.sinceEvent + l.untilEvent | r.timeline = t.timeline }

/* ---- denials (P12) -------------------------------------------------------------------------------------------- */
pred makerGE[a, b: Maker] { a = Engine or b = Writer }
fun denials[v: View, c: Character, t: lone PlotEvent]: set Denies {
  { d: Denies | d.dfrom = c and stands[v, d] and inEffect[d, t] }
}
pred deniedPath[v: View, m: MemberOf, k: Key, t: lone PlotEvent] {
  k.face = Inward and some d: denials[v, m.from, t] | makerGE[m.madeBy, d.madeBy] and target[v, d] in target[v, m].*parent
}
pred deniedStart[v: View, c: Character, g: Group, k: Key, t: lone PlotEvent] {
  k.face = Inward and some d: denials[v, c, t] | target[v, d] in g.*parent
}

/* ---- the memberships rung ---------------------------------------------------------------------------------------- */
fun rank[v: View, m: MemberOf, k: Key, a: lone Group]: Int {
  let heard = ((k.face = Outward and some a and a not in target[v, m].*parent) => 1 else 0),
      st = (m.standing = Feigned => 2 else m.standing = Contested => 1 else 0),
      rt = ((no m.route or m.route = Label) => 1 else (target[v, m] in Culture => ((m.route in Birth + Upbringing) => 0 else 1) else 0)),
      sg = (m.strength = Core => 0 else m.strength = Ordinary => 1 else 2),
      mk = (m.madeBy = Engine => 1 else 0) |
    plus[plus[plus[plus[mul[heard, 36], mul[mk, 18]], mul[st, 6]], mul[rt, 3]], sg]
}
fun livePaths[v: View, c: Character, k: Key, t: lone PlotEvent]: set MemberOf {
  { m: MemberOf | m.from = c and stands[v, m] and passes[m, k] and inEffect[m, t] and not deniedPath[v, m, k, t] }
}
fun mPaths[v: View, c: Character, k: Key, t: lone PlotEvent, a: lone Group]: Group -> Int {
  { g: Group, r: Int | some m: livePaths[v, c, k, t] | g = target[v, m] and r = rank[v, m, k, a] }
}

/* ---- the derived rungs: descent, birthplace, residence ----------------------------------------------------------- */
fun up[v: View]: Character -> Character { { x, p: Character | some po: ParentOf | stands[v, po] and po.pto = x and po.pfrom = p } }
fun birthRel[v: View]: Character -> Group {
  { p: Character, g: Group | some m: MemberOf | m.from = p and stands[v, m] and m.route = Birth and m.hold = Owned and m.standing != Feigned and g = target[v, m] }
}
fun hasBirth[v: View]: set Character { birthRel[v].Group }
fun gen1[v: View, c: Character]: set Character { c.(up[v]) }
fun gen2[v: View, c: Character]: set Character { (gen1[v, c] - hasBirth[v]).(up[v]) }
fun gen3[v: View, c: Character]: set Character { (gen2[v, c] - hasBirth[v]).(up[v]) }
fun gen4[v: View, c: Character]: set Character { (gen3[v, c] - hasBirth[v]).(up[v]) }
fun dStart[v: View, c: Character]: Group -> Int {
  ((gen1[v, c] & hasBirth[v]).(birthRel[v]) -> 1) + ((gen2[v, c] & hasBirth[v]).(birthRel[v]) -> 2) +
  ((gen3[v, c] & hasBirth[v]).(birthRel[v]) -> 3) + ((gen4[v, c] & hasBirth[v]).(birthRel[v]) -> 4)
}
fun homeCultures[v: View, x: Place]: set Culture { { c: Culture | c in v.objs and x in c.homes and ByPlace in c.routes } }
fun nearestHome[v: View, p: Place]: lone Place {
  { x: p.*within | some homeCultures[v, x] and no y: p.*within | some homeCultures[v, y] and x in y.^within }
}
fun depth[v: View, p: Place]: Int { #{ y: p.*within | nearestHome[v, p] in y.^within } }
fun placeGroups[v: View, p: Place]: set Group { homeCultures[v, nearestHome[v, p]] }
fun dPaths[v: View, c: Character, k: Key, t: lone PlotEvent]: Group -> Int {
  { g: Group, r: Int | g -> r in dStart[v, c] and not deniedStart[v, c, g, k, t] and k.scope = MemberScope }
}
fun bPaths[v: View, c: Character, k: Key, t: lone PlotEvent]: Group -> Int {
  { g: Group, r: Int | g in placeGroups[v, c.bornIn] and r = 0 and not deniedStart[v, c, g, k, t] and k.scope = MemberScope }
}
fun rPaths[v: View, c: Character, k: Key, t: lone PlotEvent]: Group -> Int {
  { g: Group, r: Int | some rs: ResidesIn | rs.rfrom = c and stands[v, rs] and inEffect[rs, t] and g in placeGroups[v, rs.rto] and
                      r = depth[v, rs.rto] and not deniedStart[v, c, g, k, t] and k.scope = MemberScope }
}

/* ---- deciding among paths: specificity, then rank, conflicts kept (P14, P15) ----------------------------------------- */
fun standingPaths[v: View, ps: Group -> Int, k: Key]: Group -> Int { { g: Group, r: Int | g -> r in ps and some firstStop[v, g, k] } }
fun survivors[v: View, ps: Group -> Int, k: Key]: Group -> Int {
  { g: Group, r: Int | g -> r in standingPaths[v, ps, k] and isValue[v, g, k] and
      no g2: (standingPaths[v, ps, k]).Int | firstStop[v, g, k] in firstStop[v, g2, k].^(tparent[v]) }
}
fun tops[v: View, ps: Group -> Int, k: Key]: Group -> Int {
  { g: Group, r: Int | g -> r in survivors[v, ps, k] and no r2: Group.(survivors[v, ps, k]) | r2 < r }
}
pred conflictIn[v: View, ps: Group -> Int, k: Key] {
  some g1, g2: (tops[v, ps, k]).Int | stmt[v, g1, k] != stmt[v, g2, k]
}

/* ---- the ladder (P13, P29) -------------------------------------------------------------------------------------- */
abstract sig Rung {}
one sig Override, Membership, Descent, Birthplace, Residence, WorldDefault, NoRung extends Rung {}
abstract sig Outcome {}
one sig Negated, Value, Conflict, NotInheritable, Unknown extends Outcome {}
abstract sig Reason {}
one sig Used, Stood, Projected_, NotInTime, FeignedNoValue, Denied, Excluded, NoDeclaration, Preempted, Outranked,
        Revoked_, Adopted_, Waits, GateFailed extends Reason {}

fun rungPaths[v: View, ru: Rung, c: Character, k: Key, t: lone PlotEvent, a: lone Group]: Group -> Int {
  ru = Membership => mPaths[v, c, k, t, a] else ru = Descent => dPaths[v, c, k, t] else
  ru = Birthplace => bPaths[v, c, k, t] else ru = Residence => rPaths[v, c, k, t] else none -> none
}
pred declared[v: View, k: Key] { (some g: Group | some decl[v, g, k]) or some World.defaults[k] }
pred answers[v: View, ru: Rung, c: Character, k: Key, t: lone PlotEvent, a: lone Group] { some survivors[v, rungPaths[v, ru, c, k, t, a], k] }
pred shortcut[v: View, c: Character, k: Key] { k in c.negates or some c.replaces[k] or not declared[v, k] or k.scope = GroupScope }

fun rungOf[v: View, c: Character, k: Key, t: lone PlotEvent, a: lone Group]: one Rung {
  (k in c.negates or some c.replaces[k]) => Override
  else (not declared[v, k] or k.scope = GroupScope) => NoRung
  else answers[v, Membership, c, k, t, a] => Membership
  else answers[v, Descent, c, k, t, a] => Descent
  else answers[v, Birthplace, c, k, t, a] => Birthplace
  else answers[v, Residence, c, k, t, a] => Residence
  else some World.defaults[k] => WorldDefault
  else NoRung
}
fun outcomeOf[v: View, c: Character, k: Key, t: lone PlotEvent, a: lone Group]: one Outcome {
  k in c.negates => Negated
  else some c.replaces[k] => Value
  else not declared[v, k] => Unknown
  else k.scope = GroupScope => NotInheritable
  else rungOf[v, c, k, t, a] in Membership + Descent + Birthplace + Residence =>
         (conflictIn[v, rungPaths[v, rungOf[v, c, k, t, a], c, k, t, a], k] => Conflict else Value)
  else rungOf[v, c, k, t, a] = WorldDefault => Value
  else Unknown
}
fun answerFrom[v: View, c: Character, k: Key, t: lone PlotEvent, a: lone Group]: set Group {
  rungOf[v, c, k, t, a] in Membership + Descent + Birthplace + Residence =>
    (tops[v, rungPaths[v, rungOf[v, c, k, t, a], c, k, t, a], k]).Int else none
}
fun answerStmt[v: View, c: Character, k: Key, t: lone PlotEvent, a: lone Group]: set Statement {
  rungOf[v, c, k, t, a] = Override => c.replaces[k]
  else rungOf[v, c, k, t, a] = WorldDefault => World.defaults[k]
  else { s: Statement | some g: answerFrom[v, c, k, t, a] | s = stmt[v, g, k] }
}
fun answer[v: View, c: Character, k: Key, t: lone PlotEvent, a: lone Group]: Outcome -> Rung -> Statement {
  outcomeOf[v, c, k, t, a] -> rungOf[v, c, k, t, a] -> answerStmt[v, c, k, t, a]
}
pred looked[v: View, ru: Rung, c: Character, k: Key, t: lone PlotEvent, a: lone Group] {
  not shortcut[v, c, k]
  ru = Membership or (ru = Descent and not answers[v, Membership, c, k, t, a])
  or (ru = Birthplace and not answers[v, Membership, c, k, t, a] and not answers[v, Descent, c, k, t, a])
  or (ru = Residence and not answers[v, Membership, c, k, t, a] and not answers[v, Descent, c, k, t, a] and not answers[v, Birthplace, c, k, t, a])
}

/* ---- notUsed: each path of each rung that was looked at, used or set aside with one reason (P16) ------------------------ */
fun mReason[v: View, m: MemberOf, k: Key, t: lone PlotEvent, a: lone Group]: one Reason {
  not stands[v, m] => (m in RevokedObj => Revoked_ else (some adopts.m) => Adopted_ else no target[v, m] => Waits else GateFailed)
  else m.hold = Projected => Projected_
  else not inEffect[m, t] => NotInTime
  else (k.face = Inward and m.standing = Feigned) => FeignedNoValue
  else deniedPath[v, m, k, t] => Denied
  else pathReason[v, target[v, m] -> rank[v, m, k, a], mPaths[v, m.from, k, t, a], k]
}
fun pathReason[v: View, p: Group -> Int, ps: Group -> Int, k: Key]: one Reason {
  no firstStop[v, p.Int, k] => NoDeclaration
  else not isValue[v, p.Int, k] => Excluded
  else p not in survivors[v, ps, k] => Preempted
  else p in tops[v, ps, k] => Used
  else Outranked
}
fun notUsed[v: View, c: Character, k: Key, t: lone PlotEvent, a: lone Group]: Rung -> (MemberOf + Group) -> Reason {
  { ru: Rung, x: MemberOf + Group, re: Reason |
      looked[v, ru, c, k, t, a] and
      ((ru = Membership and x in MemberOf and x.from = c and re = mReason[v, x, k, t, a])
       or (ru != Membership and x in Group and some r: Int | x -> r in rungPaths[v, ru, c, k, t, a] and
           re = pathReason[v, x -> r, rungPaths[v, ru, c, k, t, a], k])) }
}

/* ===================================================================================================================
   Checks
   =================================================================================================================== */

/* P8: every hierarchy has no cycle. Strictly coarser parents give the three scaled hierarchies; the culture hierarchy,
   the lexicon, analytic dependencies and parentage have their own fact. */
assert NoCycles {
  no g: Group | g in g.^parent
  no p: Place | p in p.^within
  no e: PlotEvent | e in e.^parentEvent
}
assert NoCyclesOther {
  no l: Lexicon | l in l.^extendsLex
  no a: Analytic | a in a.^dependsOn
  no c: Character | c in c.^((~pto).pfrom)
  no g: Group | g in g.^({ x, y: Group | some sp: SplinterOf | sp.sfrom = x and sp.sto = y })
}

/* P9. Local form: no step of the walk goes from an affiliate to its parent. */
assert AffiliateTakesNothing {
  all k: Key, f: Faction | f.attachment = Affiliated => f.parent not in f.(next[Full, k])
}
/* P9. Global form: an answer is never from a group above an affiliate on the path. A splinter detour can break it. */
assert AffiliateTakesNothingGlobal {
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group, ru: Rung, s: (tops[Full, rungPaths[Full, ru, c, k, t, a], k]).Int |
    rungOf[Full, c, k, t, a] = ru implies
      no h: answerFrom[Full, c, k, t, a], f: Faction |
        h != s and f.attachment = Affiliated and f in s.*parent and h in f.^parent and h in s.^parent
}
assert SplinterCarriesOnlyListed {
  all k: Key, g: Group | g.(next[Full, k]) in g.(tparent[Full]) +
    { s: Group | some sp: SplinterOf | stands[Full, sp] and sp.sfrom = g and sp.sto = s and k in sp.inherits }
}

/* P12 */
fun usedM[c: Character, k: Key, t: lone PlotEvent, a: lone Group]: set MemberOf {
  { m: MemberOf | rungOf[Full, c, k, t, a] = Membership and m in livePaths[Full, c, k, t] and
      target[Full, m] -> rank[Full, m, k, a] in tops[Full, mPaths[Full, c, k, t, a], k] }
}
assert FeignedPassesNoValue {
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group | k.face = Inward => no m: usedM[c, k, t, a] | m.standing = Feigned
}
assert ProjectedPassesNothing {
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group | no m: usedM[c, k, t, a] | m.hold = Projected
}
assert GroupTraitNeverInherited {
  // an override is the character's own word, not an inheritance, so it is left out as in the Z3 check
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group |
    k.scope = GroupScope => (rungOf[Full, c, k, t, a] in Override + NoRung and no livePaths[Full, c, k, t])
}

/* P13 */
assert NoLowerRungOverHigher {
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group | {
    (k in c.negates or some c.replaces[k]) => rungOf[Full, c, k, t, a] = Override
    not shortcut[Full, c, k] => {
      answers[Full, Membership, c, k, t, a] => rungOf[Full, c, k, t, a] = Membership
      answers[Full, Descent, c, k, t, a] => rungOf[Full, c, k, t, a] in Membership + Descent
      answers[Full, Birthplace, c, k, t, a] => rungOf[Full, c, k, t, a] in Membership + Descent + Birthplace
      answers[Full, Residence, c, k, t, a] => rungOf[Full, c, k, t, a] in Membership + Descent + Birthplace + Residence
    }
  }
}

/* P14, in the structural hierarchy the resolver uses and in the parent hierarchy the principle may mean */
assert NothingPreemptedByCoarser {
  all v: Full, c: Character, k: Key, t: lone PlotEvent, a: lone Group, ru: Rung |
    rungOf[v, c, k, t, a] = ru and ru in Membership + Descent + Birthplace + Residence implies
      no g1: (tops[v, rungPaths[v, ru, c, k, t, a], k]).Int, g2: (standingPaths[v, rungPaths[v, ru, c, k, t, a], k]).Int |
        firstStop[v, g1, k] in firstStop[v, g2, k].^(tparent[v])
}
assert NothingPreemptedByCoarserParent {
  all v: Full, c: Character, k: Key, t: lone PlotEvent, a: lone Group, ru: Rung |
    rungOf[v, c, k, t, a] = ru and ru in Membership + Descent + Birthplace + Residence implies
      no g1: (tops[v, rungPaths[v, ru, c, k, t, a], k]).Int, g2: (standingPaths[v, rungPaths[v, ru, c, k, t, a], k]).Int |
        firstStop[v, g1, k] in firstStop[v, g2, k].^parent
}

/* P15 */
assert ConflictOnlyAtEqualRank {
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group, ru: Rung | {
    rungOf[Full, c, k, t, a] = ru and ru in Membership + Descent + Birthplace + Residence implies {
      (outcomeOf[Full, c, k, t, a] = Conflict) iff
        (some g1, g2: (tops[Full, rungPaths[Full, ru, c, k, t, a], k]).Int | stmt[Full, g1, k] != stmt[Full, g2, k])
      lone Group.(tops[Full, rungPaths[Full, ru, c, k, t, a], k])
    }
  }
}

/* P16 */
assert EveryPathAccounted {
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group, ru: Rung, x: MemberOf + Group |
    (looked[Full, ru, c, k, t, a] and some notUsed[Full, c, k, t, a][ru][x]) implies one notUsed[Full, c, k, t, a][ru][x]
}
/* P16, strong reading: also the rungs never looked at. Expected to fail: the resolver does not report them. */
assert EveryPathAccountedStrong {
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group, ru: Membership + Descent + Birthplace + Residence |
    not shortcut[Full, c, k] implies (some rungPaths[Full, ru, c, k, t, a] implies some notUsed[Full, c, k, t, a][ru])
}

/* P19 */
assert EngineNeverWritesWriterEntries {
  all e: Entry | e.madeBy = Writer
  all f: Analytic + Claim + Candidate | f.madeBy = Engine
}
/* P19, P20: a value in a writer's entry that came from the text or by inference names the finding it was adopted from. */
assert EngineNeverWritesWriterEntriesTrace {
  all g: Group | g.source = SrcText => some g.adoptedFrom
  all g: Group, k: Key | g.declSource[k] in SrcText + SrcInferred => some g.declClaim[k]
}

/* P20 */
assert AdoptedOnce {
  all c: Claim | lone { g: Group, k: Key | k -> c in g.declClaim }
  all d: Candidate | lone adoptedFrom.d
  all l: Link | lone adopts.l
  all g: Group, k: Key | some g.declClaim[k] => (g.declClaim[k].source = g.declSource[k] and g.declClaim[k].canalytic = g.declAnalytic[k])
}

/* P22 */
assert FailingFindingNeverCounts {
  all v: Full, c: Character, k: Key, t: lone PlotEvent |
    no l: (livePaths[v, c, k, t] + denials[v, c, t] + { r: ResidesIn | r.rfrom = c and stands[v, r] }) |
      l.madeBy = Engine and (no l.lanalytic or l.lanalytic not in Usable or l in RevokedObj)
}

/* P25: a difference between the answer on every value and the answer on the writer's own word, as the answer record
   carries it (outcome, rung, values), is one the source check reports. The build reports the outcome and the values. */
pred reported[c: Character, k: Key, t: lone PlotEvent, a: lone Group] {
  outcomeOf[Full, c, k, t, a] != outcomeOf[OwnWord, c, k, t, a] or answerStmt[Full, c, k, t, a] != answerStmt[OwnWord, c, k, t, a] or
  answerFrom[Full, c, k, t, a] != answerFrom[OwnWord, c, k, t, a]
}
assert SourceCheckSeesEveryDifference {
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group |
    answer[Full, c, k, t, a] != answer[OwnWord, c, k, t, a] or rungOf[Full, c, k, t, a] != rungOf[OwnWord, c, k, t, a]
      implies reported[c, k, t, a]
}

/* P29 */
assert UnknownNeverFilled {
  all c: Character, k: Key, t: lone PlotEvent, a: lone Group | {
    (outcomeOf[Full, c, k, t, a] = Unknown and declared[Full, k] and k.scope = MemberScope and no c.replaces[k] and k not in c.negates)
      implies (no ru: Membership + Descent + Birthplace + Residence | answers[Full, ru, c, k, t, a]) and no World.defaults[k]
    outcomeOf[Full, c, k, t, a] in Value + Conflict implies
      (some c.replaces[k] or some World.defaults[k] or (some answerFrom[Full, c, k, t, a] and
        all g: answerFrom[Full, c, k, t, a] | some stmt[Full, g, k]))
  }
}

/* ===================================================================================================================
   Finds
   =================================================================================================================== */

/* P14: an engine link to a part that preempts the writer's link to the whole */
run P14_EnginePartPreemptsWriterWhole {
  some c: Character, k: Key, mw, me: MemberOf, t: lone PlotEvent, a: lone Group | {
    mw.from = c and me.from = c and mw.madeBy = Writer and me.madeBy = Engine
    mw in livePaths[Full, c, k, t] and me in livePaths[Full, c, k, t]
    target[Full, me] in target[Full, mw].^(~(tparent[Full]))                   // the part is below the whole
    target[Full, mw] not in answerFrom[Full, c, k, t, a]
    rungOf[Full, c, k, t, a] = Membership
  }
} for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf

/* P30: an answer that changes when an absent link is read as "not known". Z3 built two worlds that differ in one link;
   here the world with the link is Full and the world without it is the view Without. */
run P30_AnswerChangesWhenAbsenceIsNotKnown {
  some c: Character, k: Key, t: lone PlotEvent, a: lone Group, m: MemberOf | {
    m.from = c
    Without.objs = Obj - m
    answer[Without, c, k, t, a] != answer[Full, c, k, t, a]
  }
} for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
/* The view with one link left out: the world in which that link is absent. The same can be done for a ParentOf or a ResidesIn. */
lone sig Without extends View {}
fact WithoutView { all w: Without | w.srcs = Source }

/* P4, P20: two candidates for one referent that one entry can't both adopt */
run P4_TwoCandidatesOneReferent {
  some disj d1, d2: Candidate, disj g1, g2: Group | d1.referent = d2.referent and g1.adoptedFrom = d1 and g2.adoptedFrom = d2
} for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
run P4_TwoCandidatesOneWaiting {
  some disj d1, d2: Candidate | d1.referent = d2.referent and some adoptedFrom.d1 and no adoptedFrom.d2
} for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf

/* P27: a membership asked about on another timeline */
run P27_MembershipOnAnotherTimeline {
  some c: Character, k: Key, t: PlotEvent, a: lone Group, m: MemberOf | {
    m.from = c and stands[Full, m] and passes[m, k] and not placeable[m, t]
    some firstStop[Full, target[Full, m], k]
    not shortcut[Full, c, k]
  }
} for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf

/* P7: a group that needs a culture's routes and a faction's scale. A single entity cannot be both a Culture and a Faction
   (the signatures are disjoint), so the nearest instance is a family: a faction entered by birth or upbringing alone. */
run P7_FamilyFaction {
  some f: Family | some f.parent and f.routes in Birth + Upbringing
} for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf

/* ===================================================================================================================
   Checks at scope 3: three of each kind, as in the Z3 version. The ordering of Level, UnitScale and EventScale makes
   their scopes exact, so they are given here; scripts/run-alloy.sh writes the same commands at larger scopes.
   =================================================================================================================== */
check NoCycles for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check NoCyclesOther for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check AffiliateTakesNothing for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check AffiliateTakesNothingGlobal for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check SplinterCarriesOnlyListed for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check FeignedPassesNoValue for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check ProjectedPassesNothing for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check GroupTraitNeverInherited for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check NoLowerRungOverHigher for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check NothingPreemptedByCoarser for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check NothingPreemptedByCoarserParent for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check ConflictOnlyAtEqualRank for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check EveryPathAccounted for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check EveryPathAccountedStrong for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check EngineNeverWritesWriterEntries for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check EngineNeverWritesWriterEntriesTrace for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check AdoptedOnce for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check FailingFindingNeverCounts for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check SourceCheckSeesEveryDifference for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
check UnknownNeverFilled for 3 but 8 Int, 7 Level, 4 UnitScale, 3 EventScale, 3 Culture, 3 Faction, 3 Place, 3 Character, 3 Timeline, 3 PlotEvent, 3 Lexicon, 3 Analytic, 3 Claim, 3 Candidate, 3 MemberOf, 3 Denies, 3 ResidesIn, 3 TakesPartIn, 3 ParentOf, 3 SplinterOf
