"""Bounded Z3 encoding of the rules of the macro-micro model (its principles, version 0.3.0).

Encoded from the model's principles and paper; its Python reference implementation was read only to settle what a
term means.
A scope n gives n atoms to every signature, except the world (1) and the makers (2). An atom may be absent (an
existence flag), so a scope of n covers every smaller world too. Relations are Boolean or bounded-integer variables
over those atoms; the resolver is built as Z3 terms over a free question (character, key, point in time, audience).

Naming in dumps:  C# characters, G# groups (cultures first, then factions), P# places, E# plot-events, T# timelines,
K# keys, A# analytics, CL# claims, CD# candidates, LX# lexicons, M# member-of, DN# denies, RS# resides-in,
TP# takes-part-in, PO# parent-of, SP# splinter-of, S# statements (values).
"""
import z3
from z3 import If, And, Or, Not, Implies, Int, Bool, IntVal, BoolVal

W, E = 0, 1                       # makers
S_W, S_P, S_T, S_I = 0, 1, 2, 3   # sources: writer, paratext, text, inferred
ACTIVE, CONTESTED, FEIGNED, FORMER, DEFECTED = range(5)
OWNED, PROJECTED = 0, 1
R_NONE, R_BIRTH, R_UPBRINGING, R_OATH, R_PLACE, R_LABEL = -1, 0, 1, 2, 3, 4
KIND_VALUE, KIND_EXPR, KIND_DISAGREE = 0, 1, 2     # inward member, outward member, group-scope
P_MEMBER, P_DENIES, P_RESIDES, P_TAKES, P_TRAIT, P_NAME = range(6)
V = 3                                              # distinct statements (values)
LINKS = ["member", "denies", "resides", "takes", "parent", "splinter"]
STEP = dict(override=0, membership=1, descent=2, birthplace=3, residence=4, default=5, none=6)
OUT = dict(negated=0, value=1, conflict=2, notinh=3, unknown=4)


def _c(x):
    if isinstance(x, bool):
        return BoolVal(x)
    if isinstance(x, int):
        return IntVal(x)
    return x


def OR(xs):
    xs = [_c(x) for x in xs]
    return Or(xs) if len(xs) > 1 else (xs[0] if xs else BoolVal(False))


def AND(xs):
    xs = [_c(x) for x in xs]
    return And(xs) if len(xs) > 1 else (xs[0] if xs else BoolVal(True))


def SEL(idx, vals, default):
    """vals[idx] as a term; default when idx is outside 0..len-1."""
    if isinstance(idx, int):
        return _c(vals[idx]) if 0 <= idx < len(vals) else _c(default)
    r = _c(default)
    for i in range(len(vals) - 1, -1, -1):
        r = If(idx == i, _c(vals[i]), r)
    return r


def M2(mat, a, b, default=False):
    """mat[a][b] with a and b as terms."""
    if isinstance(a, int):
        return SEL(b, mat[a], default)
    return SEL(a, [SEL(b, row, default) for row in mat], default)


def lt3(a, b):
    return Or(a[0] < b[0], And(a[0] == b[0], Or(a[1] < b[1], And(a[1] == b[1], a[2] < b[2]))))


def chain_matrix(par, ex, levels):
    """C[y][x]: x is y or an ancestor of y, following par (a term per node, -1 for none)."""
    N = len(par)
    C = [[BoolVal(y == x) for x in range(N)] for y in range(N)]
    for _ in range(levels):
        C = [[Or(y == x, SEL(par[y], [C[p][x] for p in range(N)], False)) for x in range(N)] for y in range(N)]
    return C


class Model:
    def __init__(s, n, pre="", mut=(), skip=(), hier="TR"):
        s.n, s.pre, s.mut, s.skip, s.hier = n, pre, set(mut), set(skip), hier
        s.G = 2 * n
        s.dom, s.fact_list, s.vars = [], [], []
        s._views = {}
        s.make_vars()
        s.make_positions()
        s.full = View(s, False)
        s.make_facts()
        s.q = s.make_question()

    # variables ------------------------------------------------------------------------------------------------
    def I(s, name, lo, hi):
        v = Int(s.pre + name)
        s.vars.append(v)
        s.dom.append(And(v >= lo, v <= hi))
        return v

    def B(s, name):
        v = Bool(s.pre + name)
        s.vars.append(v)
        return v

    def make_vars(s):
        n, G, I, B = s.n, s.G, s.I, s.B
        R = range
        s.kex = [B(f"kex{k}") for k in R(n)]
        s.kkind = [I(f"kkind{k}", 0, 2) for k in R(n)]
        s.kscope = [I(f"kscope{k}", 0, 1) for k in R(n)]       # 0 member, 1 group
        s.kface = [I(f"kface{k}", 0, 2) for k in R(n)]         # 0 inward, 1 outward, 2 none
        s.kname = [I(f"kname{k}", 0, n - 1) for k in R(n)]
        s.wdecl = [B(f"wdecl{k}") for k in R(n)]
        s.wval = [I(f"wval{k}", 0, V - 1) for k in R(n)]
        # groups: 0..n-1 cultures, n..2n-1 factions
        s.gex = [B(f"gex{g}") for g in R(G)]
        s.gmk = [I(f"gmk{g}", 0, 1) for g in R(G)]
        s.gp = [I(f"gp{g}", -1, G - 1) for g in R(G)]
        s.us = [I(f"us{g}", 0, 3) for g in R(G)]
        s.aff = [B(f"aff{g}") for g in R(G)]
        s.isfam = [B(f"isfam{g}") for g in R(G)]
        s.adm = [[B(f"adm{g}_{r}") for r in R(4)] for g in R(G)]
        s.home = [[B(f"home{g}_{p}") for p in R(n)] for g in R(G)]
        s.esrc = [I(f"esrc{g}", 0, 3) for g in R(G)]
        s.ean = [I(f"ean{g}", -1, n - 1) for g in R(G)]
        s.fromCand = [I(f"fromCand{g}", -1, n - 1) for g in R(G)]
        s.crank = [I(f"crank{g}", 0, n - 1) for g in R(G)]
        s.wrank = [I(f"wrank{g}", 0, G) for g in R(G)]
        s.decl = [[B(f"decl{g}_{k}") for k in R(n)] for g in R(G)]
        s.val = [[I(f"val{g}_{k}", 0, V - 1) for k in R(n)] for g in R(G)]
        s.excl = [[B(f"excl{g}_{k}") for k in R(n)] for g in R(G)]
        s.dsrc = [[I(f"dsrc{g}_{k}", 0, 3) for k in R(n)] for g in R(G)]
        s.dan = [[I(f"dan{g}_{k}", -1, n - 1) for k in R(n)] for g in R(G)]
        s.dclaim = [[I(f"dclaim{g}_{k}", -1, n - 1) for k in R(n)] for g in R(G)]
        s.own = [[B(f"own{g}_{k}") for k in R(n)] for g in R(G)]
        # characters
        s.cex = [B(f"cex{c}") for c in R(n)]
        s.cmk = [I(f"cmk{c}", 0, 1) for c in R(n)]
        s.born = [I(f"born{c}", -1, n - 1) for c in R(n)]
        s.ovr = [[I(f"ovr{c}_{k}", 0, 2) for k in R(n)] for c in R(n)]       # 0 none, 1 replace, 2 negate
        s.ovrval = [[I(f"ovrval{c}_{k}", 0, V - 1) for k in R(n)] for c in R(n)]
        s.prank = [I(f"prank{c}", 0, n - 1) for c in R(n)]
        # places
        s.pex = [B(f"pex{p}") for p in R(n)]
        s.pmk = [I(f"pmk{p}", 0, 1) for p in R(n)]
        s.pp = [I(f"pp{p}", -1, n - 1) for p in R(n)]
        s.pl = [I(f"pl{p}", 0, 6) for p in R(n)]
        s.ppres = [I(f"ppres{p}", 0, 2) for p in R(n)]                       # physical, mobile, virtual
        # timelines and plot-events
        s.tex = [B(f"tex{t}") for t in R(n)]
        s.tmk = [I(f"tmk{t}", 0, 1) for t in R(n)]
        s.eex = [B(f"eex{e}") for e in R(n)]
        s.emk = [I(f"emk{e}", 0, 1) for e in R(n)]
        s.etl = [I(f"etl{e}", 0, n - 1) for e in R(n)]
        s.esc = [I(f"esc{e}", 0, 2) for e in R(n)]                           # period, event, scene
        s.epe = [I(f"epe{e}", -1, n - 1) for e in R(n)]
        s.ech = [I(f"ech{e}", 1, n) for e in R(n)]
        s.pos = [[I(f"pos{i}_{e}", 0, n) for e in R(n)] for i in R(3)]
        # lexicons: owner 0 world, 1..G groups, G+1..G+n places
        s.lex = [B(f"lex{l}") for l in R(n)]
        s.lmk = [I(f"lmk{l}", 0, 1) for l in R(n)]
        s.lown = [I(f"lown{l}", 0, G + n) for l in R(n)]
        s.lext = [I(f"lext{l}", -1, n - 1) for l in R(n)]
        s.lrank = [I(f"lrank{l}", 0, n - 1) for l in R(n)]
        # analytics
        s.aex = [B(f"aex{a}") for a in R(n)]
        s.amk = [I(f"amk{a}", 0, 1) for a in R(n)]
        s.aderiv = [B(f"aderiv{a}") for a in R(n)]
        s.dep = [[B(f"dep{a}_{b}") for b in R(n)] for a in R(n)]
        s.arank = [I(f"arank{a}", 0, n - 1) for a in R(n)]
        s.prod = [[B(f"prod{a}_{j}") for j in R(6)] for a in R(n)]
        s.hasRun = [B(f"hasRun{a}") for a in R(n)]
        s.cases = [I(f"cases{a}", 0, 4) for a in R(n)]
        s.fires = [I(f"fires{a}", 0, 4) for a in R(n)]
        s.minc = [I(f"minc{a}", 1, 3) for a in R(n)]
        s.allowed = [I(f"allowed{a}", 0, 4) for a in R(n)]
        s.hasLift = [B(f"hasLift{a}") for a in R(n)]
        s.obs = [I(f"obs{a}", 0, 4) for a in R(n)]
        s.base = [I(f"base{a}", 0, 4) for a in R(n)]
        s.minlift = [I(f"minlift{a}", 0, 4) for a in R(n)]
        # claims and candidates
        s.clex = [B(f"clex{c}") for c in R(n)]
        s.clmk = [I(f"clmk{c}", 0, 1) for c in R(n)]
        s.clsubj = [I(f"clsubj{c}", 0, G - 1) for c in R(n)]
        s.clkey = [I(f"clkey{c}", 0, n - 1) for c in R(n)]
        s.clan = [I(f"clan{c}", -1, n - 1) for c in R(n)]
        s.clsrc = [I(f"clsrc{c}", 1, 3) for c in R(n)]
        s.clrev = [B(f"clrev{c}") for c in R(n)]
        s.clval = [I(f"clval{c}", 0, V - 1) for c in R(n)]
        s.cdex = [B(f"cdex{d}") for d in R(n)]
        s.cdmk = [I(f"cdmk{d}", 0, 1) for d in R(n)]
        s.cdtype = [I(f"cdtype{d}", 0, 2) for d in R(n)]                     # culture, faction, group
        s.cdsrc = [I(f"cdsrc{d}", 1, 2) for d in R(n)]
        s.cdan = [I(f"cdan{d}", -1, n - 1) for d in R(n)]
        s.cdrev = [B(f"cdrev{d}") for d in R(n)]
        s.cdref = [I(f"cdref{d}", 0, n - 1) for d in R(n)]
        # links
        s.L = {}
        for kind in LINKS:
            L = {}
            frm_hi = G - 1 if kind == "splinter" else n - 1
            tgt_hi = {"member": G + n - 1, "denies": G + n - 1, "resides": n - 1, "takes": n - 1,
                      "parent": n - 1, "splinter": G - 1}[kind]
            L["ex"] = [B(f"{kind}_ex{i}") for i in R(n)]
            L["frm"] = [I(f"{kind}_frm{i}", 0, frm_hi) for i in R(n)]
            L["tgt"] = [I(f"{kind}_tgt{i}", 0, tgt_hi) for i in R(n)]
            L["mk"] = [I(f"{kind}_mk{i}", 0, 1) for i in R(n)]
            L["an"] = [I(f"{kind}_an{i}", -1, n - 1) for i in R(n)]
            L["src"] = [I(f"{kind}_src{i}", 0, 3) for i in R(n)]
            L["rev"] = [B(f"{kind}_rev{i}") for i in R(n)]
            L["adopts"] = [I(f"{kind}_adopts{i}", -1, n - 1) for i in R(n)]
            L["since"] = [I(f"{kind}_since{i}", -1, n - 1) for i in R(n)]
            L["until"] = [I(f"{kind}_until{i}", -1, n - 1) for i in R(n)]
            if kind == "member":
                L["route"] = [I(f"member_route{i}", -1, 4) for i in R(n)]
                L["standing"] = [I(f"member_standing{i}", 0, 4) for i in R(n)]
                L["hold"] = [I(f"member_hold{i}", 0, 1) for i in R(n)]
                L["strength"] = [I(f"member_strength{i}", 0, 2) for i in R(n)]
            if kind == "splinter":
                L["sk"] = [[B(f"splinter_sk{i}_{k}") for k in R(n)] for i in R(n)]
            s.L[kind] = L

    def make_question(s):
        n, G = s.n, s.G
        q = dict(c=s.I("qc", 0, n - 1), k=s.I("qk", 0, n - 1), t=s.I("qt", -1, n - 1), a=s.I("qa", -1, G - 1))
        s.dom.append(SEL(q["c"], s.cex, False))
        s.dom.append(SEL(q["k"], s.kex, False))
        s.dom.append(Or(q["t"] == -1, SEL(q["t"], s.eex, False)))
        s.dom.append(Or(q["a"] == -1, SEL(q["a"], s.gex, False)))
        return q

    def make_positions(s):
        """Story order of a plot-event: chronology from the period down, padded with 0 (so a prefix sorts first)."""
        n = s.n
        for e in range(n):
            pe = s.epe[e]
            ch_pe = SEL(pe, s.ech, 0)
            ch_ppe = SEL(SEL(pe, s.epe, -1), s.ech, 0)
            s.dom.append(s.pos[0][e] == If(s.esc[e] == 0, s.ech[e], If(s.esc[e] == 1, ch_pe, ch_ppe)))
            s.dom.append(s.pos[1][e] == If(s.esc[e] == 0, 0, If(s.esc[e] == 1, s.ech[e], ch_pe)))
            s.dom.append(s.pos[2][e] == If(s.esc[e] == 2, s.ech[e], 0))

    def posv(s, ref):
        return tuple(SEL(ref, s.pos[i], 0) for i in range(3))

    # time -----------------------------------------------------------------------------------------------------
    def timing(s, kind, i, qt):
        """(in effect, placeable) of link i of a kind at question point qt (-1: end of the story)."""
        L = s.L[kind]
        here = s.posv(qt)
        placeable, ok = [], []
        for ref, starts in ((L["since"][i], True), (L["until"][i], False)):
            there = s.posv(ref)
            same = SEL(ref, s.etl, -2) == SEL(qt, s.etl, -3)
            placeable.append(Or(ref == -1, same))
            cmp_ = Not(lt3(here, there)) if starts else lt3(here, there)
            ok.append(Or(ref == -1, And(same, cmp_)))
        return (If(qt == -1, L["until"][i] == -1, And(ok)), Or(qt == -1, And(placeable)))

    # facts ----------------------------------------------------------------------------------------------------
    def F(s, name, principle, expr):
        if name in s.skip or any(x.endswith("*") and name.startswith(x[:-1]) for x in s.skip):
            return
        s.fact_list.append((name, principle, expr))

    def facts(s):
        return [e for _, _, e in s.fact_list]

    def make_facts(s):
        n, G, F, R = s.n, s.G, s.F, range
        full = s.full
        usable = full.usable
        isC = lambda g: g < n
        # P2: unique keys; P6: a key's kind fixes its scope and face
        for k in R(n):
            F("P6_kind_fixes_scope_face", "P6", Implies(s.kex[k], And(
                s.kscope[k] == If(s.kkind[k] == KIND_DISAGREE, 1, 0),
                s.kface[k] == If(s.kkind[k] == KIND_VALUE, 0, If(s.kkind[k] == KIND_EXPR, 1, 2)))))
            for k2 in R(k + 1, n):
                F("P2_unique_key_names", "P2", Implies(And(s.kex[k], s.kex[k2]), s.kname[k] != s.kname[k2]))
            F("P2_world_declares_existing_key", "P2", Implies(s.wdecl[k], s.kex[k]))
        # P19: entries by the writer, findings by the engine
        for g in R(G):
            F("P19_entries_by_writer", "P19", Implies(s.gex[g], s.gmk[g] == W))
        for c in R(n):
            F("P19_entries_by_writer", "P19", Implies(s.cex[c], s.cmk[c] == W))
            F("P19_entries_by_writer", "P19", Implies(s.pex[c], s.pmk[c] == W))
            F("P19_entries_by_writer", "P19", Implies(s.eex[c], s.emk[c] == W))
            F("P19_entries_by_writer", "P19", Implies(s.tex[c], s.tmk[c] == W))
            F("P19_entries_by_writer", "P19", Implies(s.lex[c], s.lmk[c] == W))
            F("P19_findings_by_engine", "P19", Implies(s.aex[c], s.amk[c] == E))
            F("P19_findings_by_engine", "P19", Implies(s.clex[c], s.clmk[c] == E))
            F("P19_findings_by_engine", "P19", Implies(s.cdex[c], s.cdmk[c] == E))
        # groups: P3 typed ends, P7 routes, P8 hierarchy, P9 attachment
        for g in R(G):
            gp = s.gp[g]
            F("P8_parent_is_same_kind", "P3,P8", Implies(And(s.gex[g], gp >= 0),
              And(SEL(gp, s.gex, False), SEL(gp, [IntVal(1) if isC(x) == isC(g) else IntVal(0) for x in R(G)], 0) == 1)))
            F("P8_no_parent_when_absent", "P8", Implies(Not(s.gex[g]), gp == -1))
            if not isC(g):
                F("P8_faction_strictly_larger", "P8", Implies(And(s.gex[g], gp >= 0), SEL(gp, s.us, 9) < s.us[g]))
            else:
                F("P8_culture_no_circle", "P8", Implies(And(s.gex[g], gp >= 0), SEL(gp, s.crank, 9) < s.crank[g]))
            F("P9_affiliate_needs_faction_parent", "P9", Implies(s.aff[g], And(not isC(g), gp >= 0)))
            F("P7_culture_routes", "P7", Implies(And(s.gex[g], isC(g)), Or(s.adm[g][R_BIRTH], s.adm[g][R_UPBRINGING])))
            if not isC(g):
                F("P7_faction_routes", "P7", Implies(And(s.gex[g], Not(s.isfam[g])), Or(s.adm[g][2], s.adm[g][3])))
            else:
                F("P7_family_only_faction", "P7", Not(s.isfam[g]))
            F("P7_entered_by_is_stated", "P7", Implies(s.gex[g], OR(s.adm[g])))
            F("P7_home_only_places", "P7", Implies(Not(s.gex[g]), AND([Not(s.home[g][p]) for p in R(n)])))
            # P17, P20: source of an entry and the candidate it came from
            fc = s.fromCand[g]
            F("P17_entry_source", "P17", Implies(s.gex[g], Or(s.esrc[g] == S_W, s.esrc[g] == S_P, s.esrc[g] == S_T)))
            F("P17_entry_writer_has_no_analytic", "P17", Implies(s.esrc[g] == S_W, And(s.ean[g] == -1, fc == -1)))
            F("P20_entry_text_names_candidate", "P20", Implies(And(s.gex[g], s.esrc[g] == S_T), And(fc >= 0, s.ean[g] >= 0)))
            F("P20_adopt_candidate", "P20", Implies(fc >= 0, And(
                s.gex[g], SEL(fc, s.cdex, False),
                SEL(fc, s.cdsrc, -1) == s.esrc[g], SEL(fc, s.cdan, -2) == s.ean[g],
                SEL(fc, [If(isC(g), Or(s.cdtype[d] == 0, s.cdtype[d] == 2), Or(s.cdtype[d] == 1, s.cdtype[d] == 2))
                         for d in R(n)], False))))
            F("P17_entry_analytic_ok", "P17", Implies(s.ean[g] >= 0, And(SEL(s.ean[g], s.aex, False),
                SEL(s.ean[g], [s.prod[a][P_NAME] for a in R(n)], False),
                Not(SEL(s.ean[g], s.aderiv, True)))))
            for g2 in R(g + 1, G):
                F("P20_candidate_adopted_once", "P20", Implies(fc >= 0, s.fromCand[g2] != fc))
        # keys on groups: traits, exclusions, provenance and adoption of a claim (P6, P20, P17)
        for g in R(G):
            for k in R(n):
                d, e_ = s.decl[g][k], s.excl[g][k]
                F("P6_trait_on_existing", "P6", Implies(Or(d, e_), And(s.gex[g], s.kex[k])))
                F("P8_exclusion_only_of_given_key", "P6,P9", Implies(e_, And(
                    Not(d), s.gp[g] >= 0, Not(s.aff[g]), M2(full.gives, s.gp[g], k))))
                F("P20_no_stray_source", "P17", Implies(Not(d), And(s.dsrc[g][k] == 0, s.dan[g][k] == -1,
                                                                   s.dclaim[g][k] == -1, Not(s.own[g][k]))))
                ds, da, dc = s.dsrc[g][k], s.dan[g][k], s.dclaim[g][k]
                F("P17_value_writer_no_analytic", "P17", Implies(And(d, ds == S_W), And(da == -1, dc == -1)))
                F("P17_value_text_names_analytic_and_claim", "P17", Implies(And(d, ds == S_T), And(da >= 0, dc >= 0)))
                F("P17_value_inferred_names_analytic", "P17", Implies(And(d, ds == S_I), da >= 0))
                F("P17_value_analytic_ok", "P17", Implies(da >= 0, And(
                    SEL(da, s.aex, False), SEL(da, [s.prod[a][P_TRAIT] for a in R(n)], False),
                    If(ds == S_I, SEL(da, s.aderiv, False), Not(SEL(da, s.aderiv, True))))))
                F("P20_adopt_claim", "P20", Implies(dc >= 0, And(
                    d, SEL(dc, s.clex, False), SEL(dc, s.clsubj, -1) == g, SEL(dc, s.clkey, -1) == k,
                    SEL(dc, s.clsrc, -1) == ds, SEL(dc, s.clan, -2) == da,
                    Or(SEL(dc, s.clval, -1) == s.val[g][k], s.own[g][k]))))
                for g2 in R(G):
                    for k2 in R(n):
                        if (g2, k2) > (g, k):
                            F("P20_claim_adopted_once", "P20", Implies(dc >= 0, s.dclaim[g2][k2] != dc))
        # claims and candidates (P17, P19)
        for c in R(n):
            F("P17_claim_analytic", "P17", Implies(s.clex[c], And(
                SEL(s.clan[c], s.aex, False), SEL(s.clan[c], [s.prod[a][P_TRAIT] for a in R(n)], False),
                If(s.clsrc[c] == S_I, SEL(s.clan[c], s.aderiv, False), Not(SEL(s.clan[c], s.aderiv, True))),
                SEL(s.clkey[c], s.kex, False), SEL(s.clsubj[c], s.gex, False))))
            F("P17_candidate_analytic", "P17", Implies(s.cdex[c], And(
                SEL(s.cdan[c], s.aex, False), SEL(s.cdan[c], [s.prod[a][P_NAME] for a in R(n)], False),
                Not(SEL(s.cdan[c], s.aderiv, True)))))
        # characters, places
        for c in R(n):
            F("P3_character_ends", "P3", Implies(s.cex[c], Or(s.born[c] == -1, SEL(s.born[c], s.pex, False))))
            F("P3_character_ends", "P3", Implies(Not(s.cex[c]), s.born[c] == -1))
            for k in R(n):
                F("P3_override_ends", "P3", Implies(s.ovr[c][k] > 0, And(s.cex[c], s.kex[k])))
            p = s.pp[c]
            F("P8_place_parent", "P8", Implies(s.pex[c], Or(p == -1, And(SEL(p, s.pex, False), SEL(p, s.pl, 9) < s.pl[c]))))
            F("P8_place_no_parent_when_absent", "P8", Implies(Not(s.pex[c]), p == -1))
            F("P10_mobile_has_no_parent", "P10", Implies(And(s.pex[c], s.ppres[c] == 1), p == -1))
            F("P10_virtual_only_in_virtual", "P10", Implies(And(s.pex[c], s.ppres[c] == 2),
                                                           Or(p == -1, SEL(p, s.ppres, 0) == 2)))
            F("P10_physical_never_in_virtual", "P10", Implies(And(s.pex[c], s.ppres[c] != 2),
                                                             Or(p == -1, SEL(p, s.ppres, 0) != 2)))
        # plot-events (P8, P26)
        for e in R(n):
            F("P8_event_timeline", "P8", Implies(s.eex[e], SEL(s.etl[e], s.tex, False)))
            F("P8_period_has_no_parent", "P8", Implies(And(s.eex[e], s.esc[e] == 0), s.epe[e] == -1))
            F("P8_event_one_scale_up_same_timeline", "P8", Implies(And(s.eex[e], s.esc[e] > 0), And(
                s.epe[e] >= 0, SEL(s.epe[e], s.eex, False), SEL(s.epe[e], s.esc, 9) == s.esc[e] - 1,
                SEL(s.epe[e], s.etl, -1) == s.etl[e])))
            F("P8_event_no_parent_when_absent", "P8", Implies(Not(s.eex[e]), s.epe[e] == -1))
            for f in R(e + 1, n):
                F("P26_chronology_once_among_siblings", "P26", Implies(And(
                    s.eex[e], s.eex[f], s.etl[e] == s.etl[f], s.esc[e] == s.esc[f], s.epe[e] == s.epe[f]),
                    s.ech[e] != s.ech[f]))
        # lexicons (P8)
        owner_above = full.owner_above
        for l in R(n):
            x = s.lext[l]
            F("P8_lexicon_extends", "P8", Implies(And(s.lex[l], x >= 0), And(
                SEL(x, s.lex, False), SEL(x, s.lrank, 9) < s.lrank[l],
                SEL(x, [owner_above(s.lown[y], s.lown[l]) for y in R(n)], False))))
            F("P8_lexicon_no_extends_when_absent", "P8", Implies(Not(s.lex[l]), x == -1))
            F("P3_lexicon_owner_exists", "P3", Implies(s.lex[l], full.owner_exists(s.lown[l])))
        # analytics (P18, P23)
        for a in R(n):
            F("P18_derivation_has_no_controls", "P18", Implies(And(s.aex[a], s.aderiv[a]),
                                                               And(Not(s.hasRun[a]), Not(s.hasLift[a]))))
            F("P23_gate_parameters", "P23", And(s.fires[a] <= s.cases[a], s.allowed[a] <= s.cases[a],
                                                Implies(s.hasLift[a], s.hasRun[a])))
            F("P18_analytic_absent_is_bare", "P18", Implies(Not(s.aex[a]), And(
                AND([Not(s.dep[a][b]) for b in R(n)]), AND([Not(s.prod[a][j]) for j in R(6)]), Not(s.hasRun[a]))))
            for b in R(n):
                F("P8_dependencies_are_acyclic", "P8", Implies(s.dep[a][b], And(s.aex[a], s.aex[b], s.arank[b] < s.arank[a])))
        # links (P3, P11, P17, P19, P20, P26)
        for kind in LINKS:
            L = s.L[kind]
            pidx = {"member": P_MEMBER, "denies": P_DENIES, "resides": P_RESIDES, "takes": P_TAKES}.get(kind)
            for i in R(n):
                ex, frm, tgt, mk, an, src = (L[x][i] for x in ("ex", "frm", "tgt", "mk", "an", "src"))
                ad, sn, un = L["adopts"][i], L["since"][i], L["until"][i]
                # typed ends
                if kind == "splinter":
                    F("P3_typed_ends", "P3", Implies(ex, And(SEL(frm, s.gex, False), SEL(tgt, s.gex, False), frm != tgt)))
                elif kind in ("member", "denies"):
                    F("P3_typed_ends", "P3", Implies(ex, And(SEL(frm, s.cex, False), Or(
                        And(tgt < G, SEL(tgt, s.gex, False)),
                        And(tgt >= G, mk == E, SEL(tgt - G, s.cdex, False))))))
                else:
                    tx = {"resides": s.pex, "takes": s.eex, "parent": s.cex}[kind]
                    F("P3_typed_ends", "P3", Implies(ex, And(SEL(frm, s.cex, False), SEL(tgt, tx, False))))
                    if kind == "takes":
                        F("P3_takes_part_in_event_or_scene", "P3", Implies(ex, SEL(tgt, s.esc, 0) > 0))
                    if kind == "parent":
                        F("P8_parentage_no_circle", "P8", Implies(ex, And(frm != tgt, SEL(frm, s.prank, 9) < SEL(tgt, s.prank, -1))))
                # provenance and maker
                if kind in ("parent", "splinter"):
                    F("P19_writer_only_kinds", "P19", Implies(ex, And(mk == W, Or(src == S_W, src == S_P), ad == -1)))
                    F("P17_writer_only_no_analytic", "P17", Implies(ex, And(an == -1)))
                else:
                    F("P19_engine_link_never_writer", "P17,P19", Implies(And(ex, mk == E), And(
                        src != S_W, an >= 0, ad == -1, SEL(an, s.aex, False), SEL(an, [s.prod[a][pidx] for a in R(n)], False),
                        If(src == S_I, SEL(an, s.aderiv, False), Not(SEL(an, s.aderiv, True))))))
                    F("P19_writer_link_source", "P17,P19", Implies(And(ex, mk == W), src != S_I))
                    F("P17_writer_source_no_analytic", "P17", Implies(And(ex, mk == W, src == S_W), And(an == -1, ad == -1)))
                    F("P20_text_link_names_engine_link", "P20", Implies(And(ex, mk == W, src == S_T), And(ad >= 0, an >= 0)))
                    F("P20_adopt_link", "P20", Implies(ad >= 0, And(
                        ex, mk == W, src == S_T, ad != i,
                        SEL(ad, L["ex"], False), SEL(ad, L["mk"], -1) == E, SEL(ad, L["frm"], -1) == frm,
                        SEL(ad, L["an"], -2) == an,
                        (SEL(ad, full.tgv[kind], -9) == full.tgv[kind][i]) if kind in ("member", "denies")
                        else SEL(ad, L["tgt"], -1) == tgt)))
                    for j in R(i + 1, n):
                        F("P20_link_adopted_once", "P20", Implies(ad >= 0, L["adopts"][j] != ad))
                # time
                if kind in ("member", "denies", "resides"):
                    F("P26_since_until_are_events", "P26", And(Implies(sn >= 0, And(ex, SEL(sn, s.eex, False))),
                                                               Implies(un >= 0, And(ex, SEL(un, s.eex, False)))))
                    F("P26_since_before_until_one_timeline", "P26", Implies(And(sn >= 0, un >= 0), And(
                        SEL(sn, s.etl, -1) == SEL(un, s.etl, -2), lt3(s.posv(sn), s.posv(un)))))
                else:
                    F("P26_no_time_on_kind", "P26", And(sn == -1, un == -1))
                if kind == "member":
                    st, hd, rt = L["standing"][i], L["hold"][i], L["route"][i]
                    F("P11_former_defected_say_when_ended", "P11", Implies(And(ex, Or(st == FORMER, st == DEFECTED)), un >= 0))
                    F("P11_label_only_projected", "P11", Implies(And(ex, rt == R_LABEL), hd == PROJECTED))
                    F("P11_route_admitted", "P11", Implies(And(ex, rt >= 0, rt <= 3, tgt < G), M2(
                        [[s.adm[g][r] for r in R(4)] for g in R(G)], tgt, rt)))
                    F("P11_route_none_or_known", "P11", Implies(Not(ex), rt == -1))
            if kind == "splinter":
                for i in R(n):
                    ex, frm, tgt = L["ex"][i], L["frm"][i], L["tgt"][i]
                    for j in R(i + 1, n):
                        F("P9_one_splinter_source_per_group", "P9", Implies(And(ex, L["ex"][j]), L["frm"][j] != frm))
                    F("P9_splinter_not_a_part_of_what_it_left", "P9", Implies(ex, Not(M2(full.PRc, frm, tgt))))
                    for k in R(n):
                        F("P9_splinter_lists_only_keys_the_source_has", "P9", Implies(And(ex, L["sk"][i][k]),
                                                                                      M2(full.gives, tgt, k)))
                        F("P9_splinter_no_stray_keys", "P9", Implies(Not(ex), Not(L["sk"][i][k])))
                    F("ADDED_walk_terminates", "(not in the principles)", Implies(ex, And(
                        SEL(frm, s.wrank, 0) > SEL(tgt, s.wrank, 99))))
        for g in R(G):
            F("ADDED_walk_terminates", "(not in the principles)", Implies(And(s.gex[g], s.gp[g] >= 0),
                                                                    SEL(s.gp[g], s.wrank, 99) < s.wrank[g]))
        # P23: usable if and only if its dependencies are usable is the definition of View.usable (no free variable).
        # P1, P5: stated relations are the variables above; derived values are only terms (gives, usable, chains).
        s.dom_facts = None


class View:
    """The world as the resolver sees it: either every value, or only the writer's own word and the paratext."""

    def __init__(v, m, own):
        v.m, v.own = m, own
        n, G = m.n, m.G
        R = range
        ownsrc = lambda x: Or(x == S_W, x == S_P)
        keep = (lambda x: ownsrc(x)) if own else (lambda x: BoolVal(True))
        v.keep = keep
        # analytics: usable (P18, P23). Own-word analysis keeps the analytics and their runs, so the gates read the same.
        own_ok = []
        for a in R(n):
            gate = And(m.hasRun[a], m.cases[a] >= m.minc[a], m.fires[a] <= m.allowed[a],
                       Or(Not(m.hasLift[a]), m.obs[a] - m.base[a] >= m.minlift[a]))
            own_ok.append(And(m.aex[a], If(m.aderiv[a], BoolVal(True), gate)))
        u = [BoolVal(True) for _ in R(n)]
        for _ in R(n + 1):
            u = [And(own_ok[a], AND([Implies(m.dep[a][b], u[b]) for b in R(n)])) for a in R(n)]
        v.usable = u
        v.gex = [And(m.gex[g], keep(m.esrc[g])) for g in R(G)]
        par = [If(And(m.gp[g] >= 0, SEL(m.gp[g], v.gex, False)), m.gp[g], -1) for g in R(G)]
        blind = "aff_blind" in m.mut
        tp = [If(And(par[g] >= 0, Or(Not(m.aff[g]), BoolVal(blind))), par[g], -1) for g in R(G)]
        v.par, v.tp = par, tp
        v.PRc = chain_matrix(par, v.gex, n + 1)
        v.TRc = chain_matrix(tp, v.gex, n + 1)
        v.H = v.PRc if m.hier == "PR" else v.TRc
        v.decl = [[And(v.gex[g], m.decl[g][k], keep(m.dsrc[g][k])) for k in R(n)] for g in R(G)]
        v.excl = [[And(v.gex[g], m.excl[g][k]) for k in R(n)] for g in R(G)]
        v.cex = list(m.cex)
        v.pex = list(m.pex)
        # candidates adopted as entries
        v.aa = [SEL_first([(And(v.gex[g], m.fromCand[g] == d), g) for g in R(G)], -1) for d in R(n)]
        v.tgv, v.lex, v.stand = {}, {}, {}
        for kind in LINKS:
            L = m.L[kind]
            tg, lx = [], []
            for i in R(n):
                t = L["tgt"][i]
                if kind in ("member", "denies"):
                    x = If(t < G, If(SEL(t, v.gex, False), t, -1), SEL(t - G, v.aa, -1))
                    ok = And(SEL(L["frm"][i], v.cex, False), x >= 0)
                elif kind == "splinter":
                    x = If(SEL(t, v.gex, False), t, -1)
                    ok = And(SEL(L["frm"][i], v.gex, False), x >= 0)
                elif kind == "resides":
                    x = If(SEL(t, v.pex, False), t, -1)
                    ok = And(SEL(L["frm"][i], v.cex, False), x >= 0)
                else:
                    x = t
                    ok = And(SEL(L["frm"][i], v.cex, False), SEL(t, v.cex if kind == "parent" else m.eex, False))
                tg.append(x)
                lx.append(And(L["ex"][i], keep(L["src"][i]), ok))
            v.tgv[kind], v.lex[kind] = tg, lx
        for kind in LINKS:
            L = m.L[kind]
            st = []
            for i in R(n):
                adopted = OR([And(v.lex[kind][j], L["adopts"][j] == i) for j in R(n)]) if kind in (
                    "member", "denies", "resides", "takes") else BoolVal(False)
                mk_ok = BoolVal(True) if "gate_off" in m.mut else Or(L["mk"][i] == W, And(
                    L["an"][i] >= 0, SEL(L["an"][i], u, False)))
                st.append(And(v.lex[kind][i], Not(L["rev"][i]), Not(adopted), mk_ok))
            v.stand[kind] = st
        # P9, P8: what a group gives: its own declaration, or (unless it excludes) what its structural parent and a
        # splinter source it lists give.
        v.gives = [[v.decl[g][k] for k in R(n)] for g in R(G)]
        spl = m.L["splinter"]
        v.nxs = []
        for k in R(n):
            row = []
            for g in R(G):
                row.append(SEL_first([(And(v.stand["splinter"][j], spl["frm"][j] == g,
                                           Or(spl["sk"][j][k], BoolVal("spl_all" in m.mut))), v.tgv["splinter"][j])
                                      for j in R(n)], -1))
            v.nxs.append(row)
        v.nxt = [[If(tp[g] >= 0, tp[g], v.nxs[k][g]) for k in R(n)] for g in R(G)]
        for _ in R(G + 1):
            v.gives = [[Or(v.decl[g][k], And(Not(v.excl[g][k]), Or(
                SEL(tp[g], [v.gives[x][k] for x in R(G)], False),
                SEL(v.nxs[k][g], [v.gives[x][k] for x in R(G)], False)))) for k in R(n)] for g in R(G)]
        v._walk = None

    # lexicon owners: 0 world, 1..G groups, G+1..G+n places
    def owner_exists(v, o):
        m = v.m
        return Or(o == 0, And(o >= 1, o <= m.G, SEL(o - 1, v.gex, False)), And(o > m.G, SEL(o - m.G - 1, m.pex, False)))

    def owner_above(v, up, low):
        m = v.m
        G = m.G
        grp = And(up >= 1, up <= G, low >= 1, low <= G, up != low, M2(v.TRc, low - 1, up - 1))
        place_chain = chain_matrix([m.pp[p] for p in range(m.n)], None, m.n + 1)
        plc = And(up > G, low > G, up != low, M2(place_chain, low - G - 1, up - G - 1))
        return Or(And(up == 0, low != 0), grp, plc)

    def walk(v):
        """For each key and group: whether the walk up from it finds a declaration (value) or an exclusion first, and
        at which group. Neither means that no group on the way declares or excludes the key."""
        if v._walk is not None:
            return v._walk
        m = v.m
        n, G = m.n, m.G
        OV = [[BoolVal(False)] * n for _ in range(G)]
        OE = [[BoolVal(False)] * n for _ in range(G)]
        AT = [[IntVal(-1)] * n for _ in range(G)]
        for lvl in range(2 * n + 1):
            nOV = [[None] * n for _ in range(G)]
            nOE = [[None] * n for _ in range(G)]
            nAT = [[None] * n for _ in range(G)]
            for g in range(G):
                for k in range(n):
                    nx = v.nxt[g][k]
                    pOV = SEL(nx, [OV[x][k] for x in range(G)], False) if lvl else BoolVal(False)
                    pOE = SEL(nx, [OE[x][k] for x in range(G)], False) if lvl else BoolVal(False)
                    pAT = SEL(nx, [AT[x][k] for x in range(G)], -1) if lvl else IntVal(-1)
                    d_, e_ = v.decl[g][k], v.excl[g][k]
                    nOV[g][k] = Or(d_, And(Not(e_), pOV))
                    nOE[g][k] = And(Not(d_), Or(e_, pOE))
                    nAT[g][k] = If(Or(d_, e_), g, pAT)
            OV, OE, AT = nOV, nOE, nAT
        v._walk = (OV, OE, AT)
        return v._walk


def SEL_first(pairs, default):
    """The value of the first pair whose condition holds."""
    r = _c(default)
    for cond, val in reversed(pairs):
        r = If(cond, _c(val), r)
    return r


# ================================================================================================================
# The resolver, as terms over a free question (character qc, key qk, point in time qt, audience qa)
# ================================================================================================================
class Res:
    ORDER = ["membership", "descent", "birthplace", "residence"]

    def __init__(r, m, view=None, q=None):
        r.m = m
        v = r.v = view or m.full
        q = q or m.q
        r.q = q
        n, G = m.n, m.G
        R = range
        qc, qk, qt, qa = q["c"], q["k"], q["t"], q["a"]
        r.scope = SEL(qk, m.kscope, 0)
        r.face = SEL(qk, m.kface, 2)
        scope_member = r.scope == 0
        OV, OE, AT = v.walk()
        r.OVq = [SEL(qk, OV[g], False) for g in R(G)]
        r.OEq = [SEL(qk, OE[g], False) for g in R(G)]
        r.ATq = [SEL(qk, AT[g], -1) for g in R(G)]
        r.stmtq = [SEL(qk, m.val[g], 0) for g in R(G)]
        r.declq = [SEL(qk, v.decl[g], False) for g in R(G)]
        r.kdecl = Or(OR(r.declq), SEL(qk, m.wdecl, False))
        r.ovr = SEL(qc, [SEL(qk, m.ovr[c], 0) for c in R(n)], 0)
        r.ovrval = SEL(qc, [SEL(qk, m.ovrval[c], 0) for c in R(n)], 0)
        # denials in effect at the point asked about
        Ld = m.L["denies"]
        r.act = [And(v.stand["denies"][j], Ld["frm"][j] == qc, m.timing("denies", j, qt)[0]) for j in R(n)]
        r.dg = list(v.tgv["denies"])
        r.dmk = list(Ld["mk"])

        def denied_any(s_):
            return OR([And(r.act[j], M2(v.PRc, s_, r.dg[j])) for j in R(n)])
        r.denied_any = denied_any
        mut = m.mut
        # ---- rung: memberships -------------------------------------------------------------------------------
        Lm = m.L["member"]
        cm = []
        for i in R(n):
            tg = v.tgv["member"][i]
            base = And(v.lex["member"][i], Lm["frm"][i] == qc)
            stand = v.stand["member"][i]
            hold, standing = Lm["hold"][i], Lm["standing"][i]
            ti, placeable = m.timing("member", i, qt)
            proj = BoolVal(False) if "projected_passes" in mut else hold == PROJECTED
            feig = BoolVal(False) if "feigned_passes" in mut else And(r.face == 0, standing == FEIGNED)
            den = And(r.face == 0, OR([And(r.act[j], Lm["mk"][i] >= r.dmk[j], M2(v.PRc, tg, r.dg[j])) for j in R(n)]))
            scopeok = BoolVal(True) if "group_passes" in mut else scope_member
            alive = And(base, stand, scopeok, Not(proj), ti, Not(feig), Not(den))
            st = If(standing == FEIGNED, 2, If(standing == CONTESTED, 1, 0))
            rt_ = Lm["route"][i]
            rt = If(Or(rt_ == R_NONE, rt_ == R_LABEL), 1, If(tg < n, If(Or(rt_ == 0, rt_ == 1), 0, 1), 0))
            heard = If(And(r.face == 1, qa >= 0, Not(M2(v.PRc, tg, qa))), 1, 0)
            rank = heard * 200 + Lm["mk"][i] * 100 + st * 30 + rt * 10 + Lm["strength"][i]
            reasons = dict(stand=And(base, Not(stand)),
                           projected=And(base, stand, proj),
                           time=And(base, stand, Not(proj), Not(ti)),
                           feigned=And(base, stand, Not(proj), ti, feig),
                           denied=And(base, stand, Not(proj), ti, Not(feig), den))
            cm.append(dict(kind="member", i=i, alive=alive, s=tg, rank=rank, reasons=reasons, base=base, stand=stand,
                           placeable=placeable, timeok=ti))
        # ---- derived rungs: descent, birthplace, residence ---------------------------------------------------
        Lb = m.L["member"]
        hasB, bg = [], []
        for x in R(n):
            row = []
            for s_ in R(G):
                row.append(OR([And(v.stand["member"][i], Lb["frm"][i] == x, Lb["route"][i] == R_BIRTH,
                                   Lb["hold"][i] == OWNED, Lb["standing"][i] != FEIGNED, v.tgv["member"][i] == s_)
                               for i in R(n)]))
            bg.append(row)
            hasB.append(OR(row))
        Lp = m.L["parent"]
        D = max(1, n - 1)
        d = {}
        for gen in range(1, D + 1):
            for x in R(n):
                for s_ in R(G):
                    if gen == 1:
                        d[gen, x, s_] = OR([And(v.stand["parent"][j], Lp["tgt"][j] == x,
                                                SEL(Lp["frm"][j], [And(hasB[y], bg[y][s_]) for y in R(n)], False))
                                            for j in R(n)])
                    else:
                        d[gen, x, s_] = OR([And(v.stand["parent"][j], Lp["tgt"][j] == x,
                                                SEL(Lp["frm"][j], [And(Not(hasB[y]), d[gen - 1, y, s_]) for y in R(n)], False))
                                            for j in R(n)])
        cd = []
        for gen in range(1, D + 1):
            for s_ in R(G):
                alive0 = SEL(qc, [d[gen, x, s_] for x in R(n)], False)
                cd.append(dict(kind="descent", gen=gen, s=s_, alive=And(alive0, scope_member, Not(And(r.face == 0, denied_any(s_)))),
                               rank=IntVal(gen), reasons=dict(denied=And(alive0, scope_member, r.face == 0, denied_any(s_)))))
        # places: nearest home of a culture that admits members by place
        ph = [[And(s_ < n, v.gex[s_], m.home[s_][p], m.adm[s_][R_PLACE]) for s_ in R(G)] for p in R(n)]
        A = [OR(ph[p]) for p in R(n)]
        PG = [ph]
        for dd in range(1, n):
            PG.append([[And(Not(A[p]), SEL(m.pp[p], [PG[dd - 1][p2][s_] for p2 in R(n)], False)) for s_ in R(G)]
                       for p in R(n)])
        bplace = SEL(qc, m.born, -1)
        cb = []
        for s_ in R(G):
            alive0 = OR([SEL(bplace, [PG[dd][p][s_] for p in R(n)], False) for dd in R(n)])
            cb.append(dict(kind="birthplace", s=s_, alive=And(alive0, scope_member, Not(And(r.face == 0, denied_any(s_)))),
                           rank=IntVal(0), reasons=dict(denied=And(alive0, scope_member, r.face == 0, denied_any(s_)))))
        Lr = m.L["resides"]
        cr = []
        for dd in R(n):
            for s_ in R(G):
                alive0 = OR([And(v.stand["resides"][i], Lr["frm"][i] == qc, m.timing("resides", i, qt)[0],
                                 SEL(Lr["tgt"][i], [PG[dd][p][s_] for p in R(n)], False)) for i in R(n)])
                cr.append(dict(kind="residence", s=s_, alive=And(alive0, scope_member, Not(And(r.face == 0, denied_any(s_)))),
                               rank=IntVal(dd), reasons=dict(denied=And(alive0, scope_member, r.face == 0, denied_any(s_)))))
        r.rungs = {"membership": cm, "descent": cd, "birthplace": cb, "residence": cr}
        r.dec = {name: r.decide(c) for name, c in r.rungs.items()}
        # ---- the ladder --------------------------------------------------------------------------------------
        order = ["birthplace", "membership", "descent", "residence"] if "rung_swap" in mut else r.ORDER
        r.order = order
        wd = SEL(qk, m.wdecl, False)
        anydecl = Or(OR([SEL(qk, m.decl[g], False) for g in R(G)]), wd)
        tail_out = If(Or(wd, And(BoolVal("fill" in mut), anydecl)), OUT["value"], OUT["unknown"])
        tail_step = If(wd, STEP["default"], STEP["none"])
        out, step = tail_out, tail_step
        for name in reversed(order):
            dd_ = r.dec[name]
            out = If(dd_["any"], If(dd_["conflict"], OUT["conflict"], OUT["value"]), out)
            step = If(dd_["any"], STEP[name], step)
        grp_short = BoolVal(False) if "no_group_shortcut" in mut else (r.scope == 1)
        out = If(Not(r.kdecl), OUT["unknown"], If(grp_short, OUT["notinh"], out))
        step = If(Not(r.kdecl), STEP["none"], If(grp_short, STEP["none"], step))
        r.shortcut = Or(r.ovr > 0, Not(r.kdecl), grp_short)
        out = If(r.ovr == 2, OUT["negated"], If(r.ovr == 1, OUT["value"], out))
        step = If(r.ovr > 0, STEP["override"], step)
        r.out, r.step = out, step
        r.stmt_default = SEL(qk, m.wval, 0)
        r.chosen = {name: And(r.step == STEP[name], Or(r.out == OUT["value"], r.out == OUT["conflict"])) for name in order}
        r.ans = [OR([And(r.chosen[name], OR([And(c["top"], c["at"] == g) for c in r.dec[name]["cands"]]))
                     for name in order]) for g in R(G)]
        r.ans_stmt = If(r.step == STEP["override"], r.ovrval, If(r.step == STEP["default"], r.stmt_default, 0))
        # a rung is looked at when every rung before it gave nothing and nothing short-circuited
        r.considered = {}
        for pos_, name in enumerate(order):
            r.considered[name] = And(Not(r.shortcut), AND([Not(r.dec[b]["any"]) for b in order[:pos_]]))

    def decide(r, cands):
        v, m = r.v, r.m
        G = m.G
        mut = m.mut
        for c in cands:
            c["found"] = SEL(c["s"], r.OVq, False)
            c["foundx"] = SEL(c["s"], r.OEq, False)
            c["at"] = SEL(c["s"], r.ATq, -1)
            c["val"] = And(c["alive"], c["found"])
            c["exc"] = And(c["alive"], c["foundx"])
            c["none"] = And(c["alive"], Not(c["found"]), Not(c["foundx"]))
            c["std"] = Or(c["val"], c["exc"])
            c["stmt"] = SEL(c["at"], r.stmtq, 0)
        for c in cands:
            if "no_preempt" in mut:
                c["pre"] = BoolVal(False)
            else:
                above = [And(c["at"] != y, SEL(c["at"], [v.H[y][x] for x in range(G)], False)) for y in range(G)]
                c["pre"] = And(c["val"], OR([And(d["std"], SEL(d["at"], above, False)) for d in cands]))
            c["surv"] = And(c["val"], Not(c["pre"]))
        for c in cands:
            c["top"] = And(c["surv"], AND([Implies(d["surv"], c["rank"] <= d["rank"]) for d in cands]))
            c["outranked"] = And(c["surv"], Not(c["top"]))
        pairs = [(c, d) for a, c in enumerate(cands) for d in cands[a + 1:]]
        if "conflict_any" in mut:
            conflict = OR([And(c["surv"], d["surv"], c["stmt"] != d["stmt"]) for c, d in pairs])
        else:
            conflict = OR([And(c["top"], d["top"], c["stmt"] != d["stmt"]) for c, d in pairs])
        return dict(cands=cands, any=OR([c["surv"] for c in cands]), conflict=conflict)

    # records for comparing two resolutions -------------------------------------------------------------------
    def summary(r):
        """What the build's source check compares: outcome and the values with their groups."""
        return (r.out, r.ans, r.ans_stmt)

    def record(r):
        return (r.out, r.step, r.ans, r.ans_stmt)


def differ(a, b):
    """Two records (tuples of terms and lists of terms) differ."""
    parts = []
    for x, y in zip(a, b):
        if isinstance(x, list):
            parts += [p != q for p, q in zip(x, y)]
        else:
            parts.append(x != y)
    return OR(parts)


# ================================================================================================================
# Assertions (each returns a violation term: a model of it is a counterexample)
# ================================================================================================================
def closure_cycle(adj, exists):
    N = len(adj)
    T = [row[:] for row in adj]
    for _ in range(N):
        T = [[Or(T[y][x], OR([And(T[y][z], adj[z][x]) for z in range(N)])) for x in range(N)] for y in range(N)]
    return OR([And(exists[y], T[y][y]) for y in range(N)])


def ptr_adj(par, N):
    return [[par[y] == x for x in range(N)] for y in range(len(par))]


def a_NoCycles(m, r):
    """P8: cultures, factions, places and plot-events each form a hierarchy with no cycle."""
    n, G = m.n, m.G
    return OR([closure_cycle(ptr_adj(m.gp, G), m.gex), closure_cycle(ptr_adj(m.pp, n), m.pex),
               closure_cycle(ptr_adj(m.epe, n), m.eex)])


def a_NoCyclesOther(m, r):
    """The other relations the build says have no circles: lexicon extends, analytic dependencies, parentage, splinters."""
    n, G = m.n, m.G
    Lp, Ls = m.L["parent"], m.L["splinter"]
    par = [[OR([And(Lp["ex"][i], Lp["frm"][i] == a, Lp["tgt"][i] == b) for i in range(n)]) for b in range(n)] for a in range(n)]
    spl = [[OR([And(Ls["ex"][i], Ls["frm"][i] == a, Ls["tgt"][i] == b) for i in range(n)]) for b in range(G)] for a in range(G)]
    return OR([closure_cycle(ptr_adj(m.lext, n), m.lex), closure_cycle(m.dep, m.aex), closure_cycle(par, m.cex),
               closure_cycle(spl, m.gex)])


def a_NoCyclesCombined(m, r):
    """The walk's own edges (structural parent or splinter source) have no cycle, with the ADDED_walk_terminates fact off."""
    G = m.G
    v = m.full
    adj = [[OR([v.tp[g] == x] + [And(v.stand["splinter"][j], m.L["splinter"]["frm"][j] == g, m.L["splinter"]["tgt"][j] == x)
                                  for j in range(m.n)]) for x in range(G)] for g in range(G)]
    return closure_cycle(adj, m.gex)


def chosen_cands(r):
    for name in r.order:
        for c in r.dec[name]["cands"]:
            yield name, c


def a_AffiliateTakesNothing(m, r):
    """P9, local form: no step of the walk goes from an affiliate to its parent. By induction on the walk (it only follows
    these steps), nothing reaches an affiliate by its parent edge."""
    v = r.v
    return OR([And(m.gex[g], m.aff[g], v.nxt[g][k] >= 0, v.nxt[g][k] == m.gp[g]) for g in range(m.G) for k in range(m.n)])


def a_AffiliateGlobal(m, r):
    """P9, global form: an answer is never from a group above an affiliate that the path started at or passed through,
    where 'above' follows the parent edges. A splinter detour can break this form without breaking the local one."""
    v, G = r.v, m.G
    out = []
    for name, c in chosen_cands(r):
        s_, h = c["s"], c["at"]
        crossing = OR([And(m.aff[a], M2(v.PRc, s_, a), SEL(h, [v.PRc[a][x] for x in range(G)], False), h != a) for a in range(G)])
        out.append(And(r.chosen[name], c["top"], h != s_, M2(v.PRc, s_, h), crossing))
    return OR(out)


def a_SplinterCarriesOnlyListed(m, r):
    """P9, local form: every step of the walk is a structural parent edge or a splinter edge that lists the key."""
    v, n = r.v, m.n
    Ls = m.L["splinter"]
    out = []
    for g in range(m.G):
        for k in range(n):
            nx = v.nxt[g][k]
            listed = OR([And(v.stand["splinter"][j], Ls["frm"][j] == g, Ls["tgt"][j] == nx, Ls["sk"][j][k]) for j in range(n)])
            out.append(And(m.gex[g], nx >= 0, Not(And(nx == m.gp[g], Not(m.aff[g]))), Not(listed)))
    return OR(out)


def a_FeignedPassesNoValue(m, r):
    """P12: a feigned membership passes no inward value."""
    return OR([And(r.chosen["membership"], c["top"], m.L["member"]["standing"][c["i"]] == FEIGNED, r.face == 0)
               for c in r.rungs["membership"]])


def a_ProjectedPassesNothing(m, r):
    """P12: a projected membership passes no trait, inward or outward."""
    return OR([And(r.chosen["membership"], c["top"], m.L["member"]["hold"][c["i"]] == PROJECTED) for c in r.rungs["membership"]])


def a_GroupTraitNeverInherited(m, r):
    """P12: a group trait passes through no membership and answers no question as a value."""
    return And(r.scope == 1, Or(And(Or(r.out == OUT["value"], r.out == OUT["conflict"]), r.step != STEP["override"]),
                                OR([c["alive"] for c in r.rungs["membership"]]),
                                OR([c["top"] for _, c in chosen_cands(r)])))


def a_NoLowerRungOverHigher(m, r):
    """P13: no lower rung answers while a higher rung holds a surviving value."""
    P = ["membership", "descent", "birthplace", "residence"]
    out = [And(r.ovr > 0, r.step != STEP["override"])]
    for a in range(len(P)):
        for b in range(a + 1, len(P)):
            out.append(And(Not(r.shortcut), r.dec[P[a]]["any"], r.step == STEP[P[b]]))
        out.append(And(Not(r.shortcut), r.dec[P[a]]["any"], r.step == STEP["default"]))
        out.append(And(Not(r.shortcut), r.dec[P[a]]["any"], r.out == OUT["unknown"]))
    return OR(out)


def a_NothingPreemptedByCoarser(ah):
    def f(m, r):
        """P14: the answer never comes from a group that has a finer standing group in the same hierarchy (ah)."""
        v, G = r.v, m.G
        H = v.TRc if ah == "TR" else v.PRc
        out = []
        for name, c in chosen_cands(r):
            for d in r.dec[name]["cands"]:
                finer = And(d["at"] != c["at"], SEL(d["at"], [SEL(c["at"], [H[y][x] for x in range(G)], False) for y in range(G)], False))
                out.append(And(r.chosen[name], c["top"], d["std"], finer))
        return OR(out)
    return f


def a_ConflictOnlyAtEqualRank(m, r):
    """P15: a conflict is reported exactly when two undominated survivors differ, and then their ranks are equal."""
    out = []
    for name in r.order:
        cs = r.dec[name]["cands"]
        und = [And(c["surv"], AND([Not(And(d["surv"], d["rank"] < c["rank"])) for d in cs])) for c in cs]
        conf2 = OR([And(und[a], und[b], cs[a]["stmt"] != cs[b]["stmt"]) for a in range(len(cs)) for b in range(a + 1, len(cs))])
        out.append(And(r.step == STEP[name], r.chosen[name], (r.out == OUT["conflict"]) != conf2))
        out.append(And(r.chosen[name], OR([And(c["top"], d["top"], c["rank"] != d["rank"]) for c in cs for d in cs])))
    return OR(out)


def accounting(m, r, strong=False, drop=None):
    """P16: each path of each rung that was looked at is used or set aside for exactly one stated reason."""
    out = []
    for name in r.order:
        considered = BoolVal(True) if strong else r.considered[name]
        for c in r.dec[name]["cands"]:
            rs = dict(c["reasons"])
            rs["none"] = c["none"]
            rs["excluded"] = c["exc"]
            rs["preempted"] = c["pre"]
            rs["outranked"] = c["outranked"]
            if drop in rs:
                rs.pop(drop)
            used = And(considered, c["top"])
            present = And(OR([c["alive"]] + list(c["reasons"].values())), Not(r.shortcut))
            items = [used] + list(rs.values())
            two = OR([And(items[a], items[b]) for a in range(len(items)) for b in range(a + 1, len(items))])
            out.append(And(considered, present, Or(Not(OR(items)), two)))
    return out


def a_EveryPathAccounted(m, r):
    return accounting(m, r, drop="preempted" if "drop_pre" in m.mut else None)


def a_RungAnswersWhenLookedAt(m, r):
    """Lemma for P16: a rung that is looked at and has a surviving value is the rung that answers."""
    return OR([And(r.considered[name], r.dec[name]["any"], Not(r.chosen[name])) for name in r.order] +
              [And(Not(r.shortcut), AND([Not(r.dec[name]["any"]) for name in r.order]), r.step != STEP["default"], r.step != STEP["none"])])


def a_EveryPathAccountedStrong(m, r):
    """The stronger reading of P16: lower rungs that were never looked at are also paths 'not used'."""
    out = []
    for name in r.order:
        later = Not(r.considered[name])
        for c in r.dec[name]["cands"]:
            reported = OR(list(c["reasons"].values()) + [c["none"], c["exc"], c["pre"], c["outranked"], And(r.chosen[name], c["top"])])
            out.append(And(later, Not(r.shortcut), OR([c["alive"]] + list(c["reasons"].values())), Not(reported)))
    return out


def a_EngineNeverWritesWriterEntries_maker(m, r):
    """P19: every entry is the writer's; every finding is the engine's."""
    ents = [m.gmk[g] != W for g in range(m.G) if True] + [m.cmk[c] != W for c in range(m.n)] + \
        [m.pmk[c] != W for c in range(m.n)] + [m.emk[c] != W for c in range(m.n)] + [m.tmk[c] != W for c in range(m.n)] + \
        [m.lmk[c] != W for c in range(m.n)]
    exs = [m.gex[g] for g in range(m.G)] + list(m.cex) + list(m.pex) + list(m.eex) + list(m.tex) + list(m.lex)
    fnd = [And(m.aex[a], m.amk[a] != E) for a in range(m.n)] + [And(m.clex[a], m.clmk[a] != E) for a in range(m.n)] + \
        [And(m.cdex[a], m.cdmk[a] != E) for a in range(m.n)]
    return OR([And(x, e) for x, e in zip(exs, ents)] + fnd)


def a_EngineNeverWritesWriterEntries_trace(m, r):
    """P19, P20: a value in a writer's entry that came from the text or by inference names the finding it was adopted from."""
    out = []
    for g in range(m.G):
        out.append(And(m.gex[g], m.esrc[g] == S_T, m.fromCand[g] == -1))
        for k in range(m.n):
            out.append(And(m.decl[g][k], Or(m.dsrc[g][k] == S_T, m.dsrc[g][k] == S_I), m.dclaim[g][k] == -1))
    return OR(out)


def a_AdoptedOnce(m, r):
    """P20: a finding is adopted at most once, and an adoption keeps the finding's source, analytic and value."""
    n, G = m.n, m.G
    out = []
    for c in range(n):
        ad = [And(m.dclaim[g][k] == c) for g in range(G) for k in range(n)]
        for a in range(len(ad)):
            for b in range(a + 1, len(ad)):
                out.append(And(ad[a], ad[b]))
        ads = [m.fromCand[g] == c for g in range(G)]
        for a in range(G):
            for b in range(a + 1, G):
                out.append(And(ads[a], ads[b]))
    for kind in ("member", "denies", "resides", "takes"):
        L = m.L[kind]
        for i in range(n):
            for a in range(n):
                for b in range(a + 1, n):
                    out.append(And(L["adopts"][a] == i, L["adopts"][b] == i))
    for g in range(G):
        for k in range(n):
            dc = m.dclaim[g][k]
            out.append(And(dc >= 0, Or(SEL(dc, m.clsrc, -1) != m.dsrc[g][k], SEL(dc, m.clan, -2) != m.dan[g][k],
                                       And(SEL(dc, m.clval, -1) != m.val[g][k], Not(m.own[g][k])))))
        out.append(And(m.fromCand[g] >= 0, Or(SEL(m.fromCand[g], m.cdsrc, -1) != m.esrc[g], SEL(m.fromCand[g], m.cdan, -2) != m.ean[g])))
    return OR(out)


def a_FailingFindingNeverCounts(m, r):
    """P22: an engine link from a failing analytic, or a revoked one, enters no path and no denial."""
    v, n = r.v, m.n
    out = []
    for kind, counted in (("member", [c["alive"] for c in r.rungs["membership"]]),
                          ("denies", r.act),
                          ("resides", [And(v.stand["resides"][i], m.L["resides"]["frm"][i] == m.q["c"]) for i in range(n)])):
        L = m.L[kind]
        for i in range(n):
            bad = And(L["mk"][i] == E, Or(L["an"][i] == -1, Not(SEL(L["an"][i], v.usable, False)), L["rev"][i]))
            out.append(And(counted[i], bad))
    return OR(out)


def a_UnknownNeverFilled(m, r):
    """P29: unknown exactly when no rung gives a value; a value always comes from something declared."""
    v, n, G = r.v, m.n, m.G
    anything = Or(r.ovr > 0, OR([r.dec[x]["any"] for x in r.order]), SEL(m.q["k"], m.wdecl, False))
    gaps = [And(r.out == OUT["unknown"], r.kdecl, r.scope == 0, r.ovr == 0, anything),
            And(Or(r.out == OUT["value"], r.out == OUT["conflict"]), Not(anything))]
    for name in r.order:
        for c in r.dec[name]["cands"]:
            gaps.append(And(r.chosen[name], c["top"], Not(SEL(c["at"], r.declq, False))))
    gaps.append(And(r.step == STEP["default"], Not(SEL(m.q["k"], m.wdecl, False))))
    return OR(gaps)


def walk_lemmas(m, r):
    """Lemma: where the walk finds a value, the group it stops at declares the key. Proved for each group and key on its
    own, then used as an assumption in checks that read the group the walk stopped at."""
    v = r.v
    OV, OE, AT = v.walk()
    return [Implies(OV[g][k], SEL(AT[g][k], [v.decl[x][k] for x in range(m.G)], False)) for g in range(m.G) for k in range(m.n)]


def a_SourceCheck(m, r):
    """P25: a difference between the answer on every value and the answer on the writer's own word, as the answer record
    carries it (outcome, rung, values with their groups), is one the source check reports. The build's report compares
    the outcome and the values only."""
    own = Res(m, View(m, True))
    reported = differ(r.summary(), own.summary())
    return And(differ(r.record(), own.record()), Not(reported))


def a_SourceCheckTrace(m, r):
    """P25 (plan, gold row): a difference between the two answers implies a text or inferred object exists to blame."""
    own = Res(m, View(m, True))
    blame = OR([And(m.L[k]["ex"][i], Or(m.L[k]["src"][i] == S_T, m.L[k]["src"][i] == S_I)) for k in ("member", "denies", "resides")
                for i in range(m.n)] + [And(m.gex[g], m.esrc[g] == S_T) for g in range(m.G)] +
               [And(m.decl[g][k], Or(m.dsrc[g][k] == S_T, m.dsrc[g][k] == S_I)) for g in range(m.G) for k in range(m.n)])
    return And(differ(r.record(), own.record()), Not(blame))


# ================================================================================================================
# Finds (a satisfying world is the result)
# ================================================================================================================
def f_P14_engine_part_preempts_writer_whole(m, r):
    """P14: an engine link to a part preempts the writer's link to the whole."""
    Lm = m.L["member"]
    out = []
    for ci in r.rungs["membership"]:
        for cj in r.rungs["membership"]:
            if ci is cj:
                continue
            i, j = ci["i"], cj["i"]
            out.append(And(Lm["mk"][i] == W, Lm["mk"][j] == E, ci["pre"], cj["std"],
                           Not(SEL(ci["at"], r.ans, False)), Not(r.shortcut)))
    return OR(out)


def f_P27_other_timeline(m, r):
    """P27: a membership asked about on another timeline: its time can't be placed, so the path is set aside."""
    out = []
    for c in r.rungs["membership"]:
        i = c["i"]
        L = m.L["member"]
        out.append(And(c["base"], c["stand"], L["hold"][i] == OWNED, r.scope == 0, m.q["t"] >= 0, Not(c["placeable"]),
                       c["found"], Not(r.shortcut)))
    return OR(out)


def f_P7_family_faction(m, r):
    """P7: a faction entered by a culture's routes alone (birth or upbringing), with a faction's scale and parent."""
    n = m.n
    return OR([And(m.gex[g], m.isfam[g], Not(m.adm[g][2]), Not(m.adm[g][3]), Or(m.adm[g][0], m.adm[g][1]), m.gp[g] >= 0,
                   Not(m.aff[g])) for g in range(n, m.G)])


def f_P7_both_in_one_entity(m, r):
    """P7: one entity that is both a culture and a faction. The two are disjoint signatures, so this has no atom to satisfy."""
    return BoolVal(False)


def f_P4_two_candidates_one_referent(m, r):
    """P4, P20: two candidates for one referent, each adopted, so each lands in a different entry."""
    n, G = m.n, m.G
    out = []
    for d1 in range(n):
        for d2 in range(d1 + 1, n):
            for g1 in range(G):
                for g2 in range(G):
                    if g1 != g2:
                        out.append(And(m.cdex[d1], m.cdex[d2], m.cdref[d1] == m.cdref[d2], m.gex[g1], m.gex[g2],
                                       m.fromCand[g1] == d1, m.fromCand[g2] == d2))
    return OR(out)


def f_P4_one_entry_adopts_both(m, r):
    """P4, P20: one entry adopts two candidates of one referent. An entry names one candidate, so this has no model."""
    n, G = m.n, m.G
    return OR([And(m.cdex[d1], m.cdex[d2], m.cdref[d1] == m.cdref[d2], m.gex[g], m.fromCand[g] == d1, m.fromCand[g] == d2)
               for d1 in range(n) for d2 in range(d1 + 1, n) for g in range(G)])


def f_P4_waiting_pair(m, r):
    """P4, P20: two candidates for one referent, one adopted and one still waiting. No entry can adopt both."""
    n, G = m.n, m.G
    out = []
    for d1 in range(n):
        for d2 in range(n):
            if d1 != d2:
                out.append(And(m.cdex[d1], m.cdex[d2], m.cdref[d1] == m.cdref[d2], OR([m.fromCand[g] == d1 for g in range(G)]),
                               AND([m.fromCand[g] != d2 for g in range(G)])))
    return OR(out)


def p30_find(n, kind, timeout):
    """P30: two worlds that differ only in one absent link; the answer differs. Read as 'no', the first world's answer
    stands; read as 'not known', the second world is a completion that changes it."""
    mA = Model(n, pre="A_")
    mB = Model(n, pre="B_")
    rA, rB = Res(mA), Res(mB)
    s = z3.Solver()
    s.set(timeout=timeout)
    s.add(mA.dom + mA.facts() + mB.dom + mB.facts())
    ex_a, ex_b = mA.L[kind]["ex"][0], mB.L[kind]["ex"][0]
    for va, vb in zip(mA.vars, mB.vars):
        if not va.eq(ex_a):
            s.add(va == vb)
    s.add(Not(ex_a), ex_b)
    s.add(differ(rA.record(), rB.record()))
    return s, mA, mB, rA, rB


# ================================================================================================================
# Dumps, the life of a finding, and the runner
# ================================================================================================================
ST = ["active", "contested", "feigned", "former", "defected"]
SRC = ["writer", "paratext", "text", "inferred"]
RT = {-1: "-", 0: "birth", 1: "upbringing", 2: "oath", 3: "place", 4: "label"}
OUTN = {0: "negated", 1: "value", 2: "conflict", 3: "not-inheritable", 4: "unknown"}
STEPN = {0: "override", 1: "membership", 2: "descent", 3: "birthplace", 4: "residence", 5: "world default", 6: "none"}
SCALE_F = ["alliance", "organisation", "division", "unit"]
SCALE_P = ["realm", "region", "settlement", "district", "street", "site", "room"]
SCALE_E = ["period", "event", "scene"]
PRES = ["physical", "mobile", "virtual"]
KINDN = ["value (member, inward)", "expression (member, outward)", "disagreement (group)"]


def dump(m, mdl, r=None, extra=()):
    ev = lambda e: mdl.eval(e, model_completion=True)
    iv = lambda e: ev(e).as_long()
    bv = lambda e: z3.is_true(ev(e))
    n, G = m.n, m.G
    L = []
    A = lambda s_: L.append("    " + s_)
    gn = lambda g: "-" if g < 0 else f"G{g + 1}"
    cn = lambda c: "-" if c < 0 else f"C{c + 1}"
    pn = lambda p: "-" if p < 0 else f"P{p + 1}"
    en = lambda e: "end of story" if e < 0 else f"E{e + 1}"
    kn = lambda k: f"K{k + 1}"
    an = lambda a: "-" if a < 0 else f"A{a + 1}"
    tgt = lambda t: gn(t) if t < G else f"CD{t - G + 1}"
    q = m.q
    if r is not None:
        A(f"question: {cn(iv(q['c']))}, {kn(iv(q['k']))}, at {en(iv(q['t']))}, audience {gn(iv(q['a']))}")
        outs = f"answer: {OUTN[iv(r.out)]} by {STEPN[iv(r.step)]}"
        gs = [gn(g) for g in range(G) if bv(r.ans[g])]
        if gs:
            outs += f", from {', '.join(gs)}"
        A(outs)
    for k in range(n):
        if bv(m.kex[k]):
            A(f"{kn(k)}: {KINDN[iv(m.kkind[k])]}" + (f"; world default S{iv(m.wval[k]) + 1}" if bv(m.wdecl[k]) else ""))
    for g in range(G):
        if bv(m.gex[g]):
            typ = "culture" if g < n else "faction"
            bits = [f"{gn(g)} {typ}"]
            if iv(m.gp[g]) >= 0:
                bits.append(f"parent {gn(iv(m.gp[g]))}")
            if g >= n:
                bits.append(SCALE_F[iv(m.us[g])])
                if bv(m.aff[g]):
                    bits.append("affiliated")
                elif iv(m.gp[g]) >= 0:
                    bits.append("structural")
                if bv(m.isfam[g]):
                    bits.append("family")
            bits.append("routes " + "/".join(x for x, f in zip(["birth", "upbringing", "oath", "place"], m.adm[g]) if bv(f)))
            hp = [pn(p) for p in range(n) if bv(m.home[g][p])]
            if hp:
                bits.append("home " + ",".join(hp))
            ds = [f"{kn(k)}=S{iv(m.val[g][k]) + 1}({SRC[iv(m.dsrc[g][k])]})" for k in range(n) if bv(m.decl[g][k])]
            if ds:
                bits.append("declares " + " ".join(ds))
            ex_ = [kn(k) for k in range(n) if bv(m.excl[g][k])]
            if ex_:
                bits.append("excludes " + ",".join(ex_))
            if iv(m.esrc[g]) != 0:
                bits.append(f"entry source {SRC[iv(m.esrc[g])]}")
            if iv(m.fromCand[g]) >= 0:
                bits.append(f"adopted from CD{iv(m.fromCand[g]) + 1}")
            A("; ".join(bits))
    for c in range(n):
        if bv(m.cex[c]):
            bits = [f"{cn(c)} character"]
            if iv(m.born[c]) >= 0:
                bits.append(f"born in {pn(iv(m.born[c]))}")
            for k in range(n):
                o = iv(m.ovr[c][k])
                if o:
                    bits.append(f"override {kn(k)} " + ("negate" if o == 2 else f"replace S{iv(m.ovrval[c][k]) + 1}"))
            A("; ".join(bits))
    for p in range(n):
        if bv(m.pex[p]):
            A(f"{pn(p)} place; {SCALE_P[iv(m.pl[p])]}; {PRES[iv(m.ppres[p])]}" + (f"; parent {pn(iv(m.pp[p]))}" if iv(m.pp[p]) >= 0 else "")
              + ("; home of " + ",".join(gn(g) for g in range(G) if bv(m.home[g][p])) if any(bv(m.home[g][p]) for g in range(G)) else ""))
    for t in range(n):
        if bv(m.tex[t]):
            A(f"T{t + 1} timeline")
    for e in range(n):
        if bv(m.eex[e]):
            A(f"{en(e)} on T{iv(m.etl[e]) + 1}; {SCALE_E[iv(m.esc[e])]}; chronology {iv(m.ech[e])}" +
              (f"; parent {en(iv(m.epe[e]))}" if iv(m.epe[e]) >= 0 else ""))
    for a in range(n):
        if bv(m.aex[a]):
            A(f"{an(a)} {'derivation' if bv(m.aderiv[a]) else 'signal'}; usable {bv(m.full.usable[a])}; depends on "
              + (",".join(an(b) for b in range(n) if bv(m.dep[a][b])) or "-")
              + ("" if bv(m.aderiv[a]) else f"; run {iv(m.fires[a])} fires of {iv(m.cases[a])} cases" if bv(m.hasRun[a]) else "; no run"))
    for c in range(n):
        if bv(m.clex[c]):
            A(f"CL{c + 1} claim on {gn(iv(m.clsubj[c]))} {kn(iv(m.clkey[c]))}=S{iv(m.clval[c]) + 1}; {SRC[iv(m.clsrc[c])]} via {an(iv(m.clan[c]))}"
              + ("; revoked" if bv(m.clrev[c]) else ""))
        if bv(m.cdex[c]):
            A(f"CD{c + 1} candidate type {['culture', 'faction', 'group'][iv(m.cdtype[c])]}; referent {iv(m.cdref[c]) + 1}; "
              f"{SRC[iv(m.cdsrc[c])]} via {an(iv(m.cdan[c]))}")
    names = dict(member="M", denies="DN", resides="RS", takes="TP", parent="PO", splinter="SP")
    for kind in LINKS:
        Lk = m.L[kind]
        for i in range(n):
            if not bv(Lk["ex"][i]):
                continue
            f, t_ = iv(Lk["frm"][i]), iv(Lk["tgt"][i])
            fn = gn(f) if kind == "splinter" else cn(f)
            tn = {"member": tgt, "denies": tgt, "resides": pn, "takes": en, "parent": cn, "splinter": gn}[kind](t_)
            bits = [f"{names[kind]}{i + 1} {kind}: {fn} -> {tn}", ("engine" if iv(Lk["mk"][i]) == E else "writer")]
            if kind not in ("parent", "splinter"):
                bits.append(f"source {SRC[iv(Lk['src'][i])]}" + (f" via {an(iv(Lk['an'][i]))}" if iv(Lk['an'][i]) >= 0 else ""))
                if bv(Lk["rev"][i]):
                    bits.append("revoked")
                if iv(Lk["adopts"][i]) >= 0:
                    bits.append(f"adopts {names[kind]}{iv(Lk['adopts'][i]) + 1}")
            if kind == "member":
                bits += [RT[iv(Lk["route"][i])], ST[iv(Lk["standing"][i])], ["owned", "projected"][iv(Lk["hold"][i])],
                         ["core", "ordinary", "marginal"][iv(Lk["strength"][i])]]
            if kind == "splinter":
                bits.append("lists " + (",".join(kn(k) for k in range(n) if bv(Lk["sk"][i][k])) or "nothing"))
            if iv(Lk["since"][i]) >= 0:
                bits.append(f"since {en(iv(Lk['since'][i]))}")
            if iv(Lk["until"][i]) >= 0:
                bits.append(f"until {en(iv(Lk['until'][i]))}")
            A("; ".join(bits))
    for x in extra:
        A(x)
    return "\n".join(L)


def bmc_life(T, guard=True, once_guard=True):
    """P28: the life of one engine finding over T steps. Events: 0 nothing, 1 adopt, 2 withdraw, 3 the analytic passes its
    controls, 4 the analytic fails them. Returns the result of each property."""
    ev = [z3.Int(f"ev{t}") for t in range(T)]
    rev = [Bool(f"rev{t}") for t in range(T + 1)]
    ado = [Bool(f"ado{t}") for t in range(T + 1)]
    usb = [Bool(f"usb{t}") for t in range(T + 1)]
    base = [Not(rev[0]), Not(ado[0])]
    for t in range(T):
        base.append(And(ev[t] >= 0, ev[t] <= 4))
        if once_guard:
            base.append(Implies(ev[t] == 1, Not(ado[t])))
        base.append(rev[t + 1] == Or(rev[t], ev[t] == 2))
        base.append(ado[t + 1] == Or(ado[t], ev[t] == 1))
        base.append(usb[t + 1] == If(ev[t] == 3, True, If(ev[t] == 4, False, usb[t])))
    counts = [And(Not(rev[t]), Not(ado[t]), usb[t]) for t in range(T + 1)]
    props = {
        "W1 a withdrawn finding counts again": OR([And(rev[t], counts[s_]) for t in range(T + 1) for s_ in range(t, T + 1)]),
        "W2 a finding from a failing analytic counts": OR([And(Not(usb[t]), counts[t]) for t in range(T + 1)]),
        "W3 adopted more than once": z3.Sum([If(ev[t] == 1, 1, 0) for t in range(T)]) >= 2,
        "W4 an adopted finding still counts as the engine's": OR([And(ado[t], counts[t]) for t in range(T + 1)]),
        "O1 skipped while failing, unrevoked, counts again after the analytic recovers":
            OR([And(Not(usb[t]), Not(rev[t]), Not(ado[t]), counts[s_]) for t in range(T + 1) for s_ in range(t + 1, T + 1)]),
        "O2 adopted after it was withdrawn": OR([And(rev[t], ev[t] == 1) for t in range(T)]),
    }
    res = {}
    for name, p in props.items():
        s = z3.Solver()
        s.set(timeout=60000)
        s.add(base)
        s.add(p)
        t0 = time.time()
        c = s.check()
        trace = None
        if c == z3.sat:
            mdl = s.model()
            trace = [int(mdl.eval(e, model_completion=True).as_long()) for e in ev]
        res[name] = (str(c), time.time() - t0, trace)
    return res


import time, sys, json, os, io

LOG = None


def log(*a):
    line = " ".join(str(x) for x in a)
    print(line, flush=True)
    if LOG:
        LOG.write(line + "\n")
        LOG.flush()


def solve(m, violation, timeout_s, dump_res=None, extra_dump=(), facts=True, lemmas=()):
    """violation is a term, or a list of terms each checked on its own (the world is searched for any one of them)."""
    t0 = time.time()
    s = z3.Solver()
    s.set(timeout=int(timeout_s * 1000))
    s.add(m.dom)
    if facts:
        s.add(m.facts())
    for lem in lemmas:
        s.push()
        s.add(Not(lem))
        proved = s.check() == z3.unsat
        s.pop()
        if not proved:
            return "unknown", time.time() - t0, "a lemma was not proved"
        s.add(lem)
    def leaves(e, depth=0):
        if z3.is_or(e) and depth < 4:
            return [x for c_ in e.children() for x in leaves(c_, depth + 1)]
        return [e]
    parts = [x for v_ in violation for x in leaves(v_)] if isinstance(violation, list) else leaves(violation)
    verdict, text = "unsat", None
    for part in parts:
        left = timeout_s - (time.time() - t0)
        if left <= 0:
            verdict = "unknown"
            break
        s.set(timeout=int(left * 1000))
        s.push()
        s.add(part)
        c = s.check()
        if c == z3.sat:
            verdict, text = "sat", dump(m, s.model(), dump_res, extra_dump)
            s.pop()
            break
        if c == z3.unknown:
            verdict = "unknown"
        s.pop()
    return verdict, time.time() - t0, text


def build(n, mut=(), skip=(), hier="TR", view=None):
    m = Model(n, mut=mut, skip=skip, hier=hier)
    return m, Res(m)


# name, principle, builder, kwargs for the model, expected on the section's reading
ASSERTIONS = [
    ("NoCycles", "P8", a_NoCycles, {}),
    ("NoCycles (lexicon, analytic, parentage, splinter)", "P8", a_NoCyclesOther, {}),
    ("NoCycles (walk edges, ADDED_walk_terminates off)", "P8,P9", a_NoCyclesCombined, dict(skip=("ADDED_walk_terminates",))),
    ("AffiliateTakesNothing", "P9", a_AffiliateTakesNothing, {}),
    ("AffiliateTakesNothing (global form, with splinter detours)", "P9", a_AffiliateGlobal, {}),
    ("SplinterCarriesOnlyListed", "P9", a_SplinterCarriesOnlyListed, {}),
    ("FeignedPassesNoValue", "P12", a_FeignedPassesNoValue, {}),
    ("ProjectedPassesNothing", "P12", a_ProjectedPassesNothing, {}),
    ("GroupTraitNeverInherited", "P12", a_GroupTraitNeverInherited, {}),
    ("NoLowerRungOverHigher", "P13", a_NoLowerRungOverHigher, {}),
    ("NothingPreemptedByCoarser (structural hierarchy)", "P14", a_NothingPreemptedByCoarser("TR"), {}),
    ("NothingPreemptedByCoarser (parent hierarchy)", "P14", a_NothingPreemptedByCoarser("PR"), {}),
    ("ConflictOnlyAtEqualRank", "P15", a_ConflictOnlyAtEqualRank, {}),
    ("EveryPathAccounted", "P16", a_EveryPathAccounted, dict(nofacts=True)),
    ("EveryPathAccounted lemma (the rung looked at with a surviving value answers)", "P16", a_RungAnswersWhenLookedAt, {}),
    ("EveryPathAccounted (unreached rungs also count)", "P16", a_EveryPathAccountedStrong, {}),
    ("EngineNeverWritesWriterEntries (makers)", "P19", a_EngineNeverWritesWriterEntries_maker, {}),
    ("EngineNeverWritesWriterEntries (value traces its finding)", "P19,P20", a_EngineNeverWritesWriterEntries_trace, {}),
    ("AdoptedOnce", "P20", a_AdoptedOnce, {}),
    ("FailingFindingNeverCounts", "P22", a_FailingFindingNeverCounts, {}),
    ("SourceCheckSeesEveryDifference (answer record)", "P25", a_SourceCheck, {}),
    ("SourceCheckSeesEveryDifference (a difference has a text or inferred cause)", "P25", a_SourceCheckTrace, dict(cap=300)),
    ("UnknownNeverFilled", "P29", a_UnknownNeverFilled, dict(lemmas=walk_lemmas)),
]
# mutants: an assertion, the change that should break it, and where the change goes
MUTANTS = {
    "NoCycles": dict(skip=("P8_*", "ADDED_walk_terminates")),
    "AffiliateTakesNothing": dict(mut=("aff_blind",)),
    "SplinterCarriesOnlyListed": dict(mut=("spl_all",)),
    "FeignedPassesNoValue": dict(mut=("feigned_passes",)),
    "ProjectedPassesNothing": dict(mut=("projected_passes",)),
    "GroupTraitNeverInherited": dict(mut=("group_passes", "no_group_shortcut")),
    "NoLowerRungOverHigher": dict(mut=("rung_swap",)),
    "NothingPreemptedByCoarser (structural hierarchy)": dict(mut=("no_preempt",)),
    "ConflictOnlyAtEqualRank": dict(mut=("conflict_any",)),
    "EveryPathAccounted": dict(mut=("drop_pre",)),
    "EngineNeverWritesWriterEntries (makers)": dict(skip=("P19_entries_by_writer", "P19_findings_by_engine")),
    "AdoptedOnce": dict(skip=("P20_claim_adopted_once", "P20_candidate_adopted_once", "P20_link_adopted_once")),
    "FailingFindingNeverCounts": dict(mut=("gate_off",)),
    "UnknownNeverFilled": dict(mut=("fill",)),
}
FINDS = [
    ("P14: an engine link to a part preempts the writer's link to the whole", "P14", f_P14_engine_part_preempts_writer_whole),
    ("P27: a membership asked about on another timeline", "P27", f_P27_other_timeline),
    ("P4,P20: two candidates for one referent, each adopted into its own entry", "P4,P20", f_P4_two_candidates_one_referent),
    ("P4,P20: one entry adopts both candidates of one referent", "P4,P20", f_P4_one_entry_adopts_both),
    ("P4,P20: two candidates for one referent, one waiting", "P4,P20", f_P4_waiting_pair),
    ("P7: a faction entered by a culture's routes alone", "P7", f_P7_family_faction),
    ("P7: one entity that is both a culture and a faction", "P7", f_P7_both_in_one_entity),
]


def main(argv):
    global LOG
    here = os.path.dirname(os.path.abspath(__file__))
    LOG = open(os.path.join(here, "run-log.txt"), "w")
    scopes = [int(x) for x in argv[1].split(",")] if len(argv) > 1 else [3, 4, 5]
    timeout = float(argv[2]) if len(argv) > 2 else 600.0
    only = argv[3] if len(argv) > 3 else None
    log(f"macro_micro_check.py, z3 {z3.get_version_string()}, scopes {scopes}, timeout {timeout:.0f}s per check")
    results = {"assertions": [], "finds": [], "mutants": [], "p30": [], "life": [], "consistency": []}

    # facts consistent: some world with a character, a key, a group and a membership exists in scope
    for n in scopes:
        m = Model(n)
        viol = And(OR(m.gex), OR(m.cex), OR(m.kex), OR(m.pex), OR(m.eex), OR(m.L["member"]["ex"]), OR(m.aex))
        c, dt, text = solve(m, viol, timeout)
        log(f"[consistency] scope {n}: facts and a non-empty world: {c} in {dt:.1f}s")
        results["consistency"].append(dict(scope=n, result=c, time=dt))
    for name, pr, builder, kw in ASSERTIONS:
        if only and only not in name:
            continue
        for n in scopes:
            t0 = time.time()
            m, r = build(n, mut=kw.get("mut", ()), skip=kw.get("skip", ()), hier=kw.get("hier", "TR"))
            viol = builder(m, r)
            tb = time.time() - t0
            lem = kw["lemmas"](m, r) if "lemmas" in kw else ()
            c, dt, text = solve(m, viol, min(timeout, kw.get("cap", timeout)), r, facts=not kw.get("nofacts"), lemmas=lem)
            log(f"[check] {name} ({pr}) scope {n}: {'no counterexample' if c == 'unsat' else 'COUNTEREXAMPLE' if c == 'sat' else c} "
                f"(build {tb:.1f}s, solve {dt:.1f}s)")
            if text:
                log(text)
            results["assertions"].append(dict(name=name, principle=pr, scope=n, result=c, time=dt + tb, dump=text))
            if c == "unknown":
                break
    for name, pr, builder in FINDS:
        if only and only not in name:
            continue
        for n in scopes:
            t0 = time.time()
            m, r = build(n)
            viol = builder(m, r)
            tb = time.time() - t0
            c, dt, text = solve(m, viol, timeout, r)
            log(f"[find] {name} scope {n}: {'instance' if c == 'sat' else 'no instance' if c == 'unsat' else c} (build {tb:.1f}s, solve {dt:.1f}s)")
            if text:
                log(text)
            results["finds"].append(dict(name=name, principle=pr, scope=n, result=c, time=dt + tb, dump=text))
            if c == "unknown":
                break
    for kind in ("member", "parent", "resides"):
        if only and only not in "P30":
            continue
        for n in scopes:
            t0 = time.time()
            s, mA, mB, rA, rB = p30_find(n, kind, int(timeout * 1000))
            tb = time.time() - t0
            c = s.check()
            dt = time.time() - t0 - tb
            text = None
            if c == z3.sat:
                mdl = s.model()
                text = "  world A (the link is absent: read as 'no'):\n" + dump(mA, mdl, rA) + \
                       "\n  world B (the link is present: a completion):\n" + dump(mB, mdl, rB)
            log(f"[find] P30: an answer that changes when an absent {kind} link is read as 'not known' scope {n}: "
                f"{'instance' if c == z3.sat else 'no instance' if c == z3.unsat else 'timeout'} (build {tb:.1f}s, solve {dt:.1f}s)")
            if text:
                log(text)
            results["p30"].append(dict(kind=kind, scope=n, result=str(c), time=dt + tb, dump=text))
            if c == z3.unknown:
                break
    if not only or "P28" in only:
        for guard in (True, False):
            for T in (3, 6, 10):
                res = bmc_life(T, once_guard=guard)
                for k_, (c, dt, tr) in res.items():
                    log(f"[life] P28 steps {T}, adopt guard {'on' if guard else 'off'}: {k_}: {c} ({dt:.2f}s)" +
                        (f" trace {tr}" if tr else ""))
                    results["life"].append(dict(steps=T, guard=guard, prop=k_, result=c, time=dt, trace=tr))
    if not only:
        m3 = 3
        for name, pr, builder, kw in ASSERTIONS:
            if name not in MUTANTS:
                continue
            mk = MUTANTS[name]
            hier = kw.get("hier", "TR")
            t0 = time.time()
            m, r = build(m3, mut=mk.get("mut", ()), skip=mk.get("skip", ()) + tuple(kw.get("skip", ())), hier=hier)
            viol = builder(m, r)
            c, dt, text = solve(m, viol, min(timeout, 300), r, facts=not kw.get("nofacts"))
            log(f"[mutant] {name} with {mk}: scope {m3}: {'counterexample found (the check can fail)' if c == 'sat' else c} "
                f"({dt + time.time() - t0 - dt:.1f}s)")
            results["mutants"].append(dict(name=name, change=str(mk), scope=m3, result=c, time=time.time() - t0, dump=text))
    with open(os.path.join(here, "results.json"), "w") as f:
        json.dump(results, f, indent=1)
    log("done")


if __name__ == "__main__":
    main(sys.argv)
