import Circuits

/// A bounded world of the macro-micro model. A scope of n gives n atoms to every signature, except the world (1), the
/// makers (2) and the groups (n cultures, then n factions). Each atom has an existence flag, so a scope of n covers every
/// smaller world too.
final class Model {
  let n: Int
  let nG: Int
  let prefix: String
  let mut: Set<String>
  let skip: Set<String>
  let hier: String
  let cx: Circuit
  var dom: [Bit] = []
  var factList: [Fact] = []
  var vars: [ModelVariable] = []
  var fullView: View?
  var question: Question?

  var kex: [Bit] = []
  var kkind: [IntTerm] = []
  var kscope: [IntTerm] = []
  var kface: [IntTerm] = []
  var kname: [IntTerm] = []
  var wdecl: [Bit] = []
  var wval: [IntTerm] = []

  var gex: [Bit] = []
  var gmk: [IntTerm] = []
  var gp: [IntTerm] = []
  var us: [IntTerm] = []
  var aff: [Bit] = []
  var isfam: [Bit] = []
  var adm: [[Bit]] = []
  var home: [[Bit]] = []
  var esrc: [IntTerm] = []
  var ean: [IntTerm] = []
  var fromCand: [IntTerm] = []
  var crank: [IntTerm] = []
  var wrank: [IntTerm] = []
  var decl: [[Bit]] = []
  var val: [[IntTerm]] = []
  var excl: [[Bit]] = []
  var dsrc: [[IntTerm]] = []
  var dan: [[IntTerm]] = []
  var dclaim: [[IntTerm]] = []
  var own: [[Bit]] = []

  var cex: [Bit] = []
  var cmk: [IntTerm] = []
  var born: [IntTerm] = []
  var ovr: [[IntTerm]] = []
  var ovrval: [[IntTerm]] = []
  var prank: [IntTerm] = []

  var pex: [Bit] = []
  var pmk: [IntTerm] = []
  var pp: [IntTerm] = []
  var pl: [IntTerm] = []
  var ppres: [IntTerm] = []

  var tex: [Bit] = []
  var tmk: [IntTerm] = []
  var eex: [Bit] = []
  var emk: [IntTerm] = []
  var etl: [IntTerm] = []
  var esc: [IntTerm] = []
  var epe: [IntTerm] = []
  var ech: [IntTerm] = []
  var pos: [[IntTerm]] = []

  var lex: [Bit] = []
  var lmk: [IntTerm] = []
  var lown: [IntTerm] = []
  var lext: [IntTerm] = []
  var lrank: [IntTerm] = []

  var aex: [Bit] = []
  var amk: [IntTerm] = []
  var aderiv: [Bit] = []
  var dep: [[Bit]] = []
  var arank: [IntTerm] = []
  var prod: [[Bit]] = []
  var hasRun: [Bit] = []
  var cases: [IntTerm] = []
  var fires: [IntTerm] = []
  var minc: [IntTerm] = []
  var allowed: [IntTerm] = []
  var hasLift: [Bit] = []
  var obs: [IntTerm] = []
  var base: [IntTerm] = []
  var minlift: [IntTerm] = []

  var clex: [Bit] = []
  var clmk: [IntTerm] = []
  var clsubj: [IntTerm] = []
  var clkey: [IntTerm] = []
  var clan: [IntTerm] = []
  var clsrc: [IntTerm] = []
  var clrev: [Bit] = []
  var clval: [IntTerm] = []
  var cdex: [Bit] = []
  var cdmk: [IntTerm] = []
  var cdtype: [IntTerm] = []
  var cdsrc: [IntTerm] = []
  var cdan: [IntTerm] = []
  var cdrev: [Bit] = []
  var cdref: [IntTerm] = []

  var links: [LinkKind: LinkVariables] = [:]

  init(
    _ n: Int, circuit: Circuit = Circuit(), prefix: String = "", mut: Set<String> = [], skip: Set<String> = [],
    hier: String = "TR"
  ) {
    self.n = n
    nG = 2 * n
    self.prefix = prefix
    self.mut = mut
    self.skip = skip
    self.hier = hier
    cx = circuit
    makeVars()
    makePositions()
    fullView = View(self, own: false)
    makeFacts()
    question = makeQuestion()
  }

  var full: View {
    guard let fullView else { preconditionFailure("the full view is made in init") }
    return fullView
  }

  var q: Question {
    guard let question else { preconditionFailure("the question is made in init") }
    return question
  }

  func L(_ kind: LinkKind) -> LinkVariables { links[kind] ?? LinkVariables() }

  func facts() -> [Bit] { factList.map(\.expr) }

  func int(_ name: String, _ lo: Int, _ hi: Int) -> IntTerm {
    let v = cx.integer(lo, hi)
    vars.append(.integer(prefix + name, v))
    return v
  }

  func bool(_ name: String) -> Bit {
    let v = cx.input()
    vars.append(.bit(prefix + name, v))
    return v
  }

  func makeVars() {
    let n = n
    let nG = nG
    kex = (0..<n).map { bool("kex\($0)") }
    kkind = (0..<n).map { int("kkind\($0)", 0, 2) }
    kscope = (0..<n).map { int("kscope\($0)", 0, 1) }
    kface = (0..<n).map { int("kface\($0)", 0, 2) }
    kname = (0..<n).map { int("kname\($0)", 0, n - 1) }
    wdecl = (0..<n).map { bool("wdecl\($0)") }
    wval = (0..<n).map { int("wval\($0)", 0, Code.statements - 1) }
    gex = (0..<nG).map { bool("gex\($0)") }
    gmk = (0..<nG).map { int("gmk\($0)", 0, 1) }
    gp = (0..<nG).map { int("gp\($0)", -1, nG - 1) }
    us = (0..<nG).map { int("us\($0)", 0, 3) }
    aff = (0..<nG).map { bool("aff\($0)") }
    isfam = (0..<nG).map { bool("isfam\($0)") }
    adm = (0..<nG).map { g in (0..<4).map { bool("adm\(g)_\($0)") } }
    home = (0..<nG).map { g in (0..<n).map { bool("home\(g)_\($0)") } }
    esrc = (0..<nG).map { int("esrc\($0)", 0, 3) }
    ean = (0..<nG).map { int("ean\($0)", -1, n - 1) }
    fromCand = (0..<nG).map { int("fromCand\($0)", -1, n - 1) }
    crank = (0..<nG).map { int("crank\($0)", 0, n - 1) }
    wrank = (0..<nG).map { int("wrank\($0)", 0, nG) }
    decl = (0..<nG).map { g in (0..<n).map { bool("decl\(g)_\($0)") } }
    val = (0..<nG).map { g in (0..<n).map { int("val\(g)_\($0)", 0, Code.statements - 1) } }
    excl = (0..<nG).map { g in (0..<n).map { bool("excl\(g)_\($0)") } }
    dsrc = (0..<nG).map { g in (0..<n).map { int("dsrc\(g)_\($0)", 0, 3) } }
    dan = (0..<nG).map { g in (0..<n).map { int("dan\(g)_\($0)", -1, n - 1) } }
    dclaim = (0..<nG).map { g in (0..<n).map { int("dclaim\(g)_\($0)", -1, n - 1) } }
    own = (0..<nG).map { g in (0..<n).map { bool("own\(g)_\($0)") } }
    cex = (0..<n).map { bool("cex\($0)") }
    cmk = (0..<n).map { int("cmk\($0)", 0, 1) }
    born = (0..<n).map { int("born\($0)", -1, n - 1) }
    ovr = (0..<n).map { c in (0..<n).map { int("ovr\(c)_\($0)", 0, 2) } }
    ovrval = (0..<n).map { c in (0..<n).map { int("ovrval\(c)_\($0)", 0, Code.statements - 1) } }
    prank = (0..<n).map { int("prank\($0)", 0, n - 1) }
    pex = (0..<n).map { bool("pex\($0)") }
    pmk = (0..<n).map { int("pmk\($0)", 0, 1) }
    pp = (0..<n).map { int("pp\($0)", -1, n - 1) }
    pl = (0..<n).map { int("pl\($0)", 0, 6) }
    ppres = (0..<n).map { int("ppres\($0)", 0, 2) }
    tex = (0..<n).map { bool("tex\($0)") }
    tmk = (0..<n).map { int("tmk\($0)", 0, 1) }
    eex = (0..<n).map { bool("eex\($0)") }
    emk = (0..<n).map { int("emk\($0)", 0, 1) }
    etl = (0..<n).map { int("etl\($0)", 0, n - 1) }
    esc = (0..<n).map { int("esc\($0)", 0, 2) }
    epe = (0..<n).map { int("epe\($0)", -1, n - 1) }
    ech = (0..<n).map { int("ech\($0)", 1, n) }
    lex = (0..<n).map { bool("lex\($0)") }
    lmk = (0..<n).map { int("lmk\($0)", 0, 1) }
    lown = (0..<n).map { int("lown\($0)", 0, nG + n) }
    lext = (0..<n).map { int("lext\($0)", -1, n - 1) }
    lrank = (0..<n).map { int("lrank\($0)", 0, n - 1) }
    aex = (0..<n).map { bool("aex\($0)") }
    amk = (0..<n).map { int("amk\($0)", 0, 1) }
    aderiv = (0..<n).map { bool("aderiv\($0)") }
    dep = (0..<n).map { a in (0..<n).map { bool("dep\(a)_\($0)") } }
    arank = (0..<n).map { int("arank\($0)", 0, n - 1) }
    prod = (0..<n).map { a in (0..<6).map { bool("prod\(a)_\($0)") } }
    hasRun = (0..<n).map { bool("hasRun\($0)") }
    cases = (0..<n).map { int("cases\($0)", 0, 4) }
    fires = (0..<n).map { int("fires\($0)", 0, 4) }
    minc = (0..<n).map { int("minc\($0)", 1, 3) }
    allowed = (0..<n).map { int("allowed\($0)", 0, 4) }
    hasLift = (0..<n).map { bool("hasLift\($0)") }
    obs = (0..<n).map { int("obs\($0)", 0, 4) }
    base = (0..<n).map { int("base\($0)", 0, 4) }
    minlift = (0..<n).map { int("minlift\($0)", 0, 4) }
    clex = (0..<n).map { bool("clex\($0)") }
    clmk = (0..<n).map { int("clmk\($0)", 0, 1) }
    clsubj = (0..<n).map { int("clsubj\($0)", 0, nG - 1) }
    clkey = (0..<n).map { int("clkey\($0)", 0, n - 1) }
    clan = (0..<n).map { int("clan\($0)", -1, n - 1) }
    clsrc = (0..<n).map { int("clsrc\($0)", 1, 3) }
    clrev = (0..<n).map { bool("clrev\($0)") }
    clval = (0..<n).map { int("clval\($0)", 0, Code.statements - 1) }
    cdex = (0..<n).map { bool("cdex\($0)") }
    cdmk = (0..<n).map { int("cdmk\($0)", 0, 1) }
    cdtype = (0..<n).map { int("cdtype\($0)", 0, 2) }
    cdsrc = (0..<n).map { int("cdsrc\($0)", 1, 2) }
    cdan = (0..<n).map { int("cdan\($0)", -1, n - 1) }
    cdrev = (0..<n).map { bool("cdrev\($0)") }
    cdref = (0..<n).map { int("cdref\($0)", 0, n - 1) }
    for kind in LinkKind.allCases {
      let k = kind.rawValue
      let frmHigh = kind == .splinter ? nG - 1 : n - 1
      let tgtHigh: Int
      switch kind {
      case .member, .denies: tgtHigh = nG + n - 1
      case .resides, .takes, .parent: tgtHigh = n - 1
      case .splinter: tgtHigh = nG - 1
      }
      var lv = LinkVariables()
      lv.ex = (0..<n).map { bool("\(k)_ex\($0)") }
      lv.frm = (0..<n).map { int("\(k)_frm\($0)", 0, frmHigh) }
      lv.tgt = (0..<n).map { int("\(k)_tgt\($0)", 0, tgtHigh) }
      lv.mk = (0..<n).map { int("\(k)_mk\($0)", 0, 1) }
      lv.an = (0..<n).map { int("\(k)_an\($0)", -1, n - 1) }
      lv.src = (0..<n).map { int("\(k)_src\($0)", 0, 3) }
      lv.rev = (0..<n).map { bool("\(k)_rev\($0)") }
      lv.adopts = (0..<n).map { int("\(k)_adopts\($0)", -1, n - 1) }
      lv.since = (0..<n).map { int("\(k)_since\($0)", -1, n - 1) }
      lv.until = (0..<n).map { int("\(k)_until\($0)", -1, n - 1) }
      if kind == .member {
        lv.route = (0..<n).map { int("member_route\($0)", -1, 4) }
        lv.standing = (0..<n).map { int("member_standing\($0)", 0, 4) }
        lv.hold = (0..<n).map { int("member_hold\($0)", 0, 1) }
        lv.strength = (0..<n).map { int("member_strength\($0)", 0, 2) }
      }
      if kind == .splinter {
        lv.sk = (0..<n).map { i in (0..<n).map { bool("splinter_sk\(i)_\($0)") } }
      }
      links[kind] = lv
    }
  }

  func makeQuestion() -> Question {
    let question = Question(
      c: int("qc", 0, n - 1), k: int("qk", 0, n - 1), t: int("qt", -1, n - 1), a: int("qa", -1, nG - 1))
    dom.append(sel(question.c, cex, false))
    dom.append(sel(question.k, kex, false))
    dom.append(or([eq(question.t, -1), sel(question.t, eex, false)]))
    dom.append(or([eq(question.a, -1), sel(question.a, gex, false)]))
    return question
  }

  /// Story order of a plot-event: chronology from the period down, padded with 0 so that a prefix sorts first.
  func makePositions() {
    pos = [[], [], []]
    for e in 0..<n {
      let pe = epe[e]
      let chPe = sel(pe, ech, 0)
      let chPpe = sel(sel(pe, epe, -1), ech, 0)
      pos[0].append(ite(eq(esc[e], 0), ech[e], ite(eq(esc[e], 1), chPe, chPpe)))
      pos[1].append(ite(eq(esc[e], 0), const(0), ite(eq(esc[e], 1), ech[e], chPe)))
      pos[2].append(ite(eq(esc[e], 2), ech[e], const(0)))
    }
  }

  func posv(_ ref: IntTerm) -> [IntTerm] { (0..<3).map { sel(ref, pos[$0], 0) } }

  /// Whether link i of a kind is in effect at the question point, and whether its times can be placed there.
  func timing(_ kind: LinkKind, _ i: Int, _ qt: IntTerm) -> (inEffect: Bit, placeable: Bit) {
    let lv = L(kind)
    let here = posv(qt)
    var placeable: [Bit] = []
    var ok: [Bit] = []
    for (ref, starts) in [(lv.since[i], true), (lv.until[i], false)] {
      let there = posv(ref)
      let same = eq(sel(ref, etl, -2), sel(qt, etl, -3))
      placeable.append(or([eq(ref, -1), same]))
      let cmp = starts ? not(lt3(here, there)) : lt3(here, there)
      ok.append(or([eq(ref, -1), and([same, cmp])]))
    }
    return (ite(eq(qt, -1), eq(lv.until[i], -1), and(ok)), or([eq(qt, -1), and(placeable)]))
  }

  func F(_ name: String, _ principle: String, _ expr: Bit) {
    if skip.contains(name) || skip.contains(where: { $0.hasSuffix("*") && name.hasPrefix(String($0.dropLast())) }) {
      return
    }
    factList.append(Fact(name: name, principle: principle, expr: expr))
  }
}
