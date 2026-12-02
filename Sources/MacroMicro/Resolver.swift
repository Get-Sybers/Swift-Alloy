import Circuits

/// The resolver, as terms over the model's free question (character, key, point in time, audience).
final class Resolver {
  static let order = ["membership", "descent", "birthplace", "residence"]

  unowned let m: Model
  let v: View
  let q: Question
  let scope: IntTerm
  let face: IntTerm
  let ovq: [Bit]
  let oeq: [Bit]
  let atq: [IntTerm]
  let stmtq: [IntTerm]
  let declq: [Bit]
  let kdecl: Bit
  let ovr: IntTerm
  let ovrval: IntTerm
  let act: [Bit]
  let dg: [IntTerm]
  let dmk: [IntTerm]
  var rungs: [String: [PathCandidate]] = [:]
  var dec: [String: RungDecision] = [:]
  var order: [String] = Resolver.order
  var out = IntTerm(constant: 0)
  var step = IntTerm(constant: 0)
  var shortcut: Bit = .false
  var stmtDefault = IntTerm(constant: 0)
  var chosen: [String: Bit] = [:]
  var ans: [Bit] = []
  var ansStmt = IntTerm(constant: 0)
  var considered: [String: Bit] = [:]

  init(_ m: Model, view: View? = nil, question: Question? = nil) {
    self.m = m
    let v = view ?? m.full
    self.v = v
    let q = question ?? m.q
    self.q = q
    let n = m.n
    let nG = m.nG
    let qc = q.c
    let qk = q.k
    let qt = q.t
    let qa = q.a
    scope = m.sel(qk, m.kscope, 0)
    face = m.sel(qk, m.kface, 2)
    let scopeMember = m.eq(scope, 0)
    let (ov, oe, at) = v.walk()
    ovq = (0..<nG).map { m.sel(qk, ov[$0], false) }
    oeq = (0..<nG).map { m.sel(qk, oe[$0], false) }
    atq = (0..<nG).map { m.sel(qk, at[$0], -1) }
    stmtq = (0..<nG).map { m.sel(qk, m.val[$0], 0) }
    declq = (0..<nG).map { m.sel(qk, v.decl[$0], false) }
    kdecl = m.or([m.or(declq), m.sel(qk, m.wdecl, false)])
    ovr = m.sel(qc, (0..<n).map { m.sel(qk, m.ovr[$0], 0) }, 0)
    ovrval = m.sel(qc, (0..<n).map { m.sel(qk, m.ovrval[$0], 0) }, 0)
    let ld = m.L(.denies)
    let standDenies = v.stand[.denies] ?? []
    act = (0..<n).map { j in m.and([standDenies[j], m.eq(ld.frm[j], qc), m.timing(.denies, j, qt).inEffect]) }
    dg = v.tgv[.denies] ?? []
    dmk = ld.mk
    let mut = m.mut
    let face = face
    let act = act
    let dg = dg
    let dmk = dmk
    let deniedAny = { (s: IntTerm) -> Bit in m.or((0..<n).map { j in m.and([act[j], m.m2(v.prc, s, dg[j])]) }) }

    let lm = m.L(.member)
    let tgvMember = v.tgv[.member] ?? []
    let lexMember = v.lex[.member] ?? []
    let standMember = v.stand[.member] ?? []
    var cm: [PathCandidate] = []
    for i in 0..<n {
      let tg = tgvMember[i]
      let base = m.and([lexMember[i], m.eq(lm.frm[i], qc)])
      let stand = standMember[i]
      let hold = lm.hold[i]
      let standing = lm.standing[i]
      let (ti, placeable) = m.timing(.member, i, qt)
      let proj = mut.contains("projected_passes") ? Bit.false : m.eq(hold, Code.projected)
      let feig = mut.contains("feigned_passes") ? Bit.false : m.and([m.eq(face, 0), m.eq(standing, Code.feigned)])
      let den = m.and([
        m.eq(face, 0),
        m.or((0..<n).map { j in m.and([act[j], m.ge(lm.mk[i], dmk[j]), m.m2(v.prc, tg, dg[j])]) }),
      ])
      let scopeOK = mut.contains("group_passes") ? Bit.true : scopeMember
      let alive = m.and([base, stand, scopeOK, m.not(proj), ti, m.not(feig), m.not(den)])
      let st = m.ite(m.eq(standing, Code.feigned), 2, m.ite(m.eq(standing, Code.contested), 1, 0))
      let rtv = lm.route[i]
      let rt = m.ite(
        m.or([m.eq(rtv, Code.routeNone), m.eq(rtv, Code.routeLabel)]), 1,
        m.ite(m.lt(tg, n), m.ite(m.or([m.eq(rtv, 0), m.eq(rtv, 1)]), 0, 1), m.const(0)))
      let heard = m.ite(m.and([m.eq(face, 1), m.ge(qa, 0), m.not(m.m2(v.prc, tg, qa))]), 1, 0)
      let rank = [m.cx.scale(heard, 200), m.cx.scale(lm.mk[i], 100), m.cx.scale(st, 30), m.cx.scale(rt, 10)]
        .reduce(lm.strength[i]) { m.cx.add($0, $1) }
      let reasons: [(String, Bit)] = [
        ("stand", m.and([base, m.not(stand)])),
        ("projected", m.and([base, stand, proj])),
        ("time", m.and([base, stand, m.not(proj), m.not(ti)])),
        ("feigned", m.and([base, stand, m.not(proj), ti, feig])),
        ("denied", m.and([base, stand, m.not(proj), ti, m.not(feig), den])),
      ]
      let c = PathCandidate(kind: "member", i: i, alive: alive, s: tg, rank: rank, reasons: reasons)
      c.base = base
      c.stand = stand
      c.placeable = placeable
      c.timeok = ti
      cm.append(c)
    }

    var hasB: [Bit] = []
    var bg: [[Bit]] = []
    for x in 0..<n {
      let row = (0..<nG).map { s in
        m.or(
          (0..<n).map { i in
            m.and([
              standMember[i], m.eq(lm.frm[i], x), m.eq(lm.route[i], Code.routeBirth), m.eq(lm.hold[i], Code.owned),
              m.ne(lm.standing[i], Code.feigned), m.eq(tgvMember[i], s),
            ])
          })
      }
      bg.append(row)
      hasB.append(m.or(row))
    }
    let lp = m.L(.parent)
    let standParent = v.stand[.parent] ?? []
    let depth = max(1, n - 1)
    var d: [[[Bit]]] = []
    for gen in 1...depth {
      let level = (0..<n).map { x in
        (0..<nG).map { s in
          m.or(
            (0..<n).map { j in
              let fromParent =
                gen == 1
                ? (0..<n).map { y in m.and([hasB[y], bg[y][s]]) }
                : (0..<n).map { y in m.and([m.not(hasB[y]), d[gen - 2][y][s]]) }
              return m.and([standParent[j], m.eq(lp.tgt[j], x), m.sel(lp.frm[j], fromParent, false)])
            })
        }
      }
      d.append(level)
    }
    var cd: [PathCandidate] = []
    for gen in 1...depth {
      for s in 0..<nG {
        let alive0 = m.sel(qc, (0..<n).map { d[gen - 1][$0][s] }, false)
        let denied = deniedAny(m.const(s))
        cd.append(
          PathCandidate(
            kind: "descent", gen: gen, alive: m.and([alive0, scopeMember, m.not(m.and([m.eq(face, 0), denied]))]),
            s: m.const(s), rank: m.const(gen),
            reasons: [("denied", m.and([alive0, scopeMember, m.eq(face, 0), denied]))]))
      }
    }
    let ph = (0..<n).map { p in
      (0..<nG).map { s in m.and([m.bit(s < n), v.gex[s], m.home[s][p], m.adm[s][Code.routePlace]]) }
    }
    let homed = ph.map { m.or($0) }
    var pg = [ph]
    for dd in 1..<max(1, n) {
      let previous = pg[dd - 1]
      pg.append(
        (0..<n).map { p in
          (0..<nG).map { s in m.and([m.not(homed[p]), m.sel(m.pp[p], (0..<n).map { previous[$0][s] }, false)]) }
        })
    }
    let bplace = m.sel(qc, m.born, -1)
    var cb: [PathCandidate] = []
    for s in 0..<nG {
      let alive0 = m.or((0..<n).map { dd in m.sel(bplace, (0..<n).map { pg[dd][$0][s] }, false) })
      let denied = deniedAny(m.const(s))
      cb.append(
        PathCandidate(
          kind: "birthplace", alive: m.and([alive0, scopeMember, m.not(m.and([m.eq(face, 0), denied]))]),
          s: m.const(s), rank: m.const(0), reasons: [("denied", m.and([alive0, scopeMember, m.eq(face, 0), denied]))]))
    }
    let lr = m.L(.resides)
    let standResides = v.stand[.resides] ?? []
    var cr: [PathCandidate] = []
    for dd in 0..<n {
      for s in 0..<nG {
        let alive0 = m.or(
          (0..<n).map { i in
            m.and([
              standResides[i], m.eq(lr.frm[i], qc), m.timing(.resides, i, qt).inEffect,
              m.sel(lr.tgt[i], (0..<n).map { pg[dd][$0][s] }, false),
            ])
          })
        let denied = deniedAny(m.const(s))
        cr.append(
          PathCandidate(
            kind: "residence", alive: m.and([alive0, scopeMember, m.not(m.and([m.eq(face, 0), denied]))]),
            s: m.const(s), rank: m.const(dd), reasons: [("denied", m.and([alive0, scopeMember, m.eq(face, 0), denied]))]
          ))
      }
    }
    rungs = ["membership": cm, "descent": cd, "birthplace": cb, "residence": cr]
    for name in Resolver.order { dec[name] = decide(rungs[name] ?? []) }
    makeLadder()
  }

  func decision(_ name: String) -> RungDecision { dec[name] ?? RungDecision(cands: [], any: .false, conflict: .false) }

  func makeLadder() {
    let m = m
    let qk = q.k
    let mut = m.mut
    order = mut.contains("rung_swap") ? ["birthplace", "membership", "descent", "residence"] : Resolver.order
    let wd = m.sel(qk, m.wdecl, false)
    let anydecl = m.or([m.or((0..<m.nG).map { m.sel(qk, m.decl[$0], false) }), wd])
    var out = m.ite(
      m.or([wd, m.and([m.bit(mut.contains("fill")), anydecl])]), Code.outValue, Code.outUnknown)
    var step = m.ite(wd, Code.stepDefault, Code.stepNone)
    for name in order.reversed() {
      let d = decision(name)
      out = m.ite(d.any, m.ite(d.conflict, Code.outConflict, Code.outValue), out)
      step = m.ite(d.any, Code.step[name] ?? Code.stepNone, step)
    }
    let groupShortcut = mut.contains("no_group_shortcut") ? Bit.false : m.eq(scope, 1)
    out = m.ite(m.not(kdecl), m.const(Code.outUnknown), m.ite(groupShortcut, Code.outNotInheritable, out))
    step = m.ite(m.not(kdecl), m.const(Code.stepNone), m.ite(groupShortcut, Code.stepNone, step))
    shortcut = m.or([m.gt(ovr, 0), m.not(kdecl), groupShortcut])
    out = m.ite(m.eq(ovr, 2), m.const(Code.outNegated), m.ite(m.eq(ovr, 1), Code.outValue, out))
    step = m.ite(m.gt(ovr, 0), Code.stepOverride, step)
    self.out = out
    self.step = step
    stmtDefault = m.sel(qk, m.wval, 0)
    for name in order {
      chosen[name] = m.and([
        m.eq(step, Code.step[name] ?? Code.stepNone), m.or([m.eq(out, Code.outValue), m.eq(out, Code.outConflict)]),
      ])
    }
    ans = (0..<m.nG).map { g in
      m.or(
        order.map { name in
          m.and([chosen[name] ?? .false, m.or(decision(name).cands.map { c in m.and([c.top, m.eq(c.at, g)]) })])
        })
    }
    ansStmt = m.ite(
      m.eq(step, Code.stepOverride), ovrval, m.ite(m.eq(step, Code.stepDefault), stmtDefault, m.const(0)))
    for (position, name) in order.enumerated() {
      considered[name] = m.and([m.not(shortcut), m.and(order.prefix(position).map { m.not(decision($0).any) })])
    }
  }

  func decide(_ cands: [PathCandidate]) -> RungDecision {
    let m = m
    let nG = m.nG
    for c in cands {
      c.found = m.sel(c.s, ovq, false)
      c.foundx = m.sel(c.s, oeq, false)
      c.at = m.sel(c.s, atq, -1)
      c.val = m.and([c.alive, c.found])
      c.exc = m.and([c.alive, c.foundx])
      c.none = m.and([c.alive, m.not(c.found), m.not(c.foundx)])
      c.std = m.or([c.val, c.exc])
      c.stmt = m.sel(c.at, stmtq, 0)
    }
    let h = v.h
    for c in cands {
      if m.mut.contains("no_preempt") {
        c.pre = .false
      } else {
        let above = (0..<nG).map { y in m.and([m.ne(c.at, y), m.sel(c.at, h[y], false)]) }
        c.pre = m.and([c.val, m.or(cands.map { d in m.and([d.std, m.sel(d.at, above, false)]) })])
      }
      c.surv = m.and([c.val, m.not(c.pre)])
    }
    for c in cands {
      c.top = m.and([c.surv, m.and(cands.map { d in m.implies(d.surv, m.le(c.rank, d.rank)) })])
      c.outranked = m.and([c.surv, m.not(c.top)])
    }
    var pairs: [Bit] = []
    let any = m.mut.contains("conflict_any")
    for (a, c) in cands.enumerated() {
      for d in cands[(a + 1)...] {
        pairs.append(any ? m.and([c.surv, d.surv, m.ne(c.stmt, d.stmt)]) : m.and([c.top, d.top, m.ne(c.stmt, d.stmt)]))
      }
    }
    return RungDecision(cands: cands, any: m.or(cands.map(\.surv)), conflict: m.or(pairs))
  }

  /// What the build's source check compares: the outcome and the values with their groups.
  func summary() -> [Term] { [.integer(out)] + ans.map(Term.bit) + [.integer(ansStmt)] }

  func record() -> [Term] { [.integer(out), .integer(step)] + ans.map(Term.bit) + [.integer(ansStmt)] }
}
