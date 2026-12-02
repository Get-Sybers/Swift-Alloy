import Circuits

/// The world as the resolver sees it: either every value, or only the writer's own word and the paratext.
final class View {
  unowned let m: Model
  let own: Bool
  var usable: [Bit] = []
  var gex: [Bit] = []
  var par: [IntTerm] = []
  var tp: [IntTerm] = []
  var prc: [[Bit]] = []
  var trc: [[Bit]] = []
  var decl: [[Bit]] = []
  var excl: [[Bit]] = []
  var cex: [Bit] = []
  var pex: [Bit] = []
  var aa: [IntTerm] = []
  var tgv: [LinkKind: [IntTerm]] = [:]
  var lex: [LinkKind: [Bit]] = [:]
  var stand: [LinkKind: [Bit]] = [:]
  var gives: [[Bit]] = []
  var nxs: [[IntTerm]] = []
  var nxt: [[IntTerm]] = []
  var walked: (ov: [[Bit]], oe: [[Bit]], at: [[IntTerm]])?

  /// The hierarchy that specificity reads: structural, or parent with affiliates.
  var h: [[Bit]] { m.hier == "PR" ? prc : trc }

  init(_ m: Model, own: Bool) {
    self.m = m
    self.own = own
    let n = m.n
    let nG = m.nG
    let keep = { (x: IntTerm) -> Bit in own ? m.or([m.eq(x, Code.sourceWriter), m.eq(x, Code.sourceParatext)]) : .true }
    var ownOK: [Bit] = []
    for a in 0..<n {
      let gate = m.and([
        m.hasRun[a], m.ge(m.cases[a], m.minc[a]), m.le(m.fires[a], m.allowed[a]),
        m.or([m.not(m.hasLift[a]), m.ge(m.cx.subtract(m.obs[a], m.base[a]), m.minlift[a])]),
      ])
      ownOK.append(m.and([m.aex[a], m.ite(m.aderiv[a], .true, gate)]))
    }
    var u = [Bit](repeating: .true, count: n)
    for _ in 0...n {
      let previous = u
      u = (0..<n).map { a in m.and([ownOK[a], m.and((0..<n).map { b in m.implies(m.dep[a][b], previous[b]) })]) }
    }
    usable = u
    gex = (0..<nG).map { m.and([m.gex[$0], keep(m.esrc[$0])]) }
    let gexView = gex
    par = (0..<nG).map { g in m.ite(m.and([m.ge(m.gp[g], 0), m.sel(m.gp[g], gexView, false)]), m.gp[g], m.const(-1)) }
    let blind = m.mut.contains("aff_blind")
    let parView = par
    tp = (0..<nG).map { g in
      m.ite(m.and([m.ge(parView[g], 0), m.or([m.not(m.aff[g]), m.bit(blind)])]), parView[g], m.const(-1))
    }
    prc = m.chainMatrix(par, n + 1)
    trc = m.chainMatrix(tp, n + 1)
    decl = (0..<nG).map { g in (0..<n).map { k in m.and([gexView[g], m.decl[g][k], keep(m.dsrc[g][k])]) } }
    excl = (0..<nG).map { g in (0..<n).map { k in m.and([gexView[g], m.excl[g][k]]) } }
    cex = m.cex
    pex = m.pex
    aa = (0..<n).map { d in m.selFirst((0..<nG).map { g in (m.and([gexView[g], m.eq(m.fromCand[g], d)]), m.const(g)) }, -1) }
    for kind in LinkKind.allCases {
      let lv = m.L(kind)
      var tg: [IntTerm] = []
      var lx: [Bit] = []
      for i in 0..<n {
        let t = lv.tgt[i]
        let x: IntTerm
        let ok: Bit
        switch kind {
        case .member, .denies:
          x = m.ite(m.lt(t, nG), m.ite(m.sel(t, gexView, false), t, m.const(-1)), m.sel(t.shifted(by: -nG), aa, -1))
          ok = m.and([m.sel(lv.frm[i], cex, false), m.ge(x, 0)])
        case .splinter:
          x = m.ite(m.sel(t, gexView, false), t, m.const(-1))
          ok = m.and([m.sel(lv.frm[i], gexView, false), m.ge(x, 0)])
        case .resides:
          x = m.ite(m.sel(t, pex, false), t, m.const(-1))
          ok = m.and([m.sel(lv.frm[i], cex, false), m.ge(x, 0)])
        case .takes, .parent:
          x = t
          ok = m.and([m.sel(lv.frm[i], cex, false), m.sel(t, kind == .parent ? cex : m.eex, false)])
        }
        tg.append(x)
        lx.append(m.and([lv.ex[i], keep(lv.src[i]), ok]))
      }
      tgv[kind] = tg
      lex[kind] = lx
    }
    let gateOff = m.mut.contains("gate_off")
    for kind in LinkKind.allCases {
      let lv = m.L(kind)
      let lx = lex[kind] ?? []
      stand[kind] = (0..<n).map { i in
        let adopted =
          kind.product != nil ? m.or((0..<n).map { j in m.and([lx[j], m.eq(lv.adopts[j], i)]) }) : Bit.false
        let mkOK =
          gateOff
          ? Bit.true
          : m.or([m.eq(lv.mk[i], Code.writer), m.and([m.ge(lv.an[i], 0), m.sel(lv.an[i], u, false)])])
        return m.and([lx[i], m.not(lv.rev[i]), m.not(adopted), mkOK])
      }
    }
    let spl = m.L(.splinter)
    let standSplinter = stand[.splinter] ?? []
    let tgvSplinter = tgv[.splinter] ?? []
    let all = m.mut.contains("spl_all")
    nxs = (0..<n).map { k in
      (0..<nG).map { g in
        m.selFirst(
          (0..<n).map { j in
            (m.and([standSplinter[j], m.eq(spl.frm[j], g), m.or([spl.sk[j][k], m.bit(all)])]), tgvSplinter[j])
          }, -1)
      }
    }
    let nxsView = nxs
    let tpView = tp
    nxt = (0..<nG).map { g in (0..<n).map { k in m.ite(m.ge(tpView[g], 0), tpView[g], nxsView[k][g]) } }
    var gv = decl
    let declView = decl
    let exclView = excl
    for _ in 0...nG {
      let previous = gv
      gv = (0..<nG).map { g in
        (0..<n).map { k in
          let column = (0..<nG).map { previous[$0][k] }
          return m.or([
            declView[g][k],
            m.and([
              m.not(exclView[g][k]), m.or([m.sel(tpView[g], column, false), m.sel(nxsView[k][g], column, false)]),
            ]),
          ])
        }
      }
    }
    gives = gv
  }

  /// Lexicon owners: 0 the world, 1...G the groups, G+1...G+n the places.
  func ownerExists(_ o: IntTerm) -> Bit {
    m.or([
      m.eq(o, 0), m.and([m.ge(o, 1), m.le(o, m.nG), m.sel(o.shifted(by: -1), gex, false)]),
      m.and([m.gt(o, m.nG), m.sel(o.shifted(by: -m.nG - 1), m.pex, false)]),
    ])
  }

  func ownerAbove(_ up: IntTerm, _ low: IntTerm) -> Bit {
    let nG = m.nG
    let grp = m.and([
      m.ge(up, 1), m.le(up, nG), m.ge(low, 1), m.le(low, nG), m.ne(up, low),
      m.m2(trc, low.shifted(by: -1), up.shifted(by: -1)),
    ])
    let placeChain = m.chainMatrix(m.pp, m.n + 1)
    let plc = m.and([
      m.gt(up, nG), m.gt(low, nG), m.ne(up, low), m.m2(placeChain, low.shifted(by: -nG - 1), up.shifted(by: -nG - 1)),
    ])
    return m.or([m.and([m.eq(up, 0), m.ne(low, 0)]), grp, plc])
  }

  /// For each key and group: whether the walk up from it finds a declaration (value) or an exclusion first, and at
  /// which group. Neither means that no group on the way declares or excludes the key.
  func walk() -> (ov: [[Bit]], oe: [[Bit]], at: [[IntTerm]]) {
    if let walked { return walked }
    let n = m.n
    let nG = m.nG
    var ov = [[Bit]](repeating: [Bit](repeating: .false, count: n), count: nG)
    var oe = ov
    var at = [[IntTerm]](repeating: [IntTerm](repeating: m.const(-1), count: n), count: nG)
    for level in 0...(2 * n) {
      var nov = ov
      var noe = oe
      var nat = at
      for g in 0..<nG {
        for k in 0..<n {
          let nx = nxt[g][k]
          let pov = level > 0 ? m.sel(nx, (0..<nG).map { ov[$0][k] }, false) : Bit.false
          let poe = level > 0 ? m.sel(nx, (0..<nG).map { oe[$0][k] }, false) : Bit.false
          let pat = level > 0 ? m.sel(nx, (0..<nG).map { at[$0][k] }, -1) : m.const(-1)
          let d = decl[g][k]
          let e = excl[g][k]
          nov[g][k] = m.or([d, m.and([m.not(e), pov])])
          noe[g][k] = m.and([m.not(d), m.or([e, poe])])
          nat[g][k] = m.ite(m.or([d, e]), m.const(g), pat)
        }
      }
      ov = nov
      oe = noe
      at = nat
    }
    walked = (ov, oe, at)
    return (ov, oe, at)
  }
}
