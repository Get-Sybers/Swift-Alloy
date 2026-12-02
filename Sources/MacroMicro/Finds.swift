import Circuits

/// The finds: situations asked about, where a satisfying world is the result.
enum Finds {
  /// P14: an engine link to a part preempts the writer's link to the whole.
  static func enginePartPreemptsWriterWhole(_ m: Model, _ r: Resolver) -> Bit {
    let lm = m.L(.member)
    let cands = r.rungs["membership"] ?? []
    var out: [Bit] = []
    for ci in cands {
      for cj in cands where ci !== cj {
        out.append(
          m.and([
            m.eq(lm.mk[ci.i], Code.writer), m.eq(lm.mk[cj.i], Code.engine), ci.pre, cj.std,
            m.not(m.sel(ci.at, r.ans, false)), m.not(r.shortcut),
          ]))
      }
    }
    return m.or(out)
  }

  /// P27: a membership asked about on another timeline: its time can't be placed, so the path is set aside.
  static func otherTimeline(_ m: Model, _ r: Resolver) -> Bit {
    let lm = m.L(.member)
    return m.or(
      (r.rungs["membership"] ?? []).map { c in
        m.and([
          c.base, c.stand, m.eq(lm.hold[c.i], Code.owned), m.eq(r.scope, 0), m.ge(m.q.t, 0), m.not(c.placeable), c.found,
          m.not(r.shortcut),
        ])
      })
  }

  /// P7: a faction entered by a culture's routes alone (birth or upbringing), with a faction's scale and parent.
  static func familyFaction(_ m: Model, _ r: Resolver) -> Bit {
    m.or(
      (m.n..<m.nG).map { g in
        m.and([
          m.gex[g], m.isfam[g], m.not(m.adm[g][2]), m.not(m.adm[g][3]), m.or([m.adm[g][0], m.adm[g][1]]),
          m.ge(m.gp[g], 0), m.not(m.aff[g]),
        ])
      })
  }

  /// P7: one entity that is both a culture and a faction. The two are disjoint, so this has no atom to satisfy.
  static func bothInOneEntity(_ m: Model, _ r: Resolver) -> Bit { .false }

  /// P4, P20: two candidates for one referent, each adopted, so each lands in a different entry.
  static func twoCandidatesOneReferent(_ m: Model, _ r: Resolver) -> Bit {
    var out: [Bit] = []
    for d1 in 0..<m.n {
      for d2 in (d1 + 1)..<m.n {
        for g1 in 0..<m.nG {
          for g2 in 0..<m.nG where g1 != g2 {
            out.append(
              m.and([
                m.cdex[d1], m.cdex[d2], m.eq(m.cdref[d1], m.cdref[d2]), m.gex[g1], m.gex[g2],
                m.eq(m.fromCand[g1], d1), m.eq(m.fromCand[g2], d2),
              ]))
          }
        }
      }
    }
    return m.or(out)
  }

  /// P4, P20: one entry adopts two candidates of one referent. An entry names one candidate, so this has no model.
  static func oneEntryAdoptsBoth(_ m: Model, _ r: Resolver) -> Bit {
    var out: [Bit] = []
    for d1 in 0..<m.n {
      for d2 in (d1 + 1)..<m.n {
        for g in 0..<m.nG {
          out.append(
            m.and([
              m.cdex[d1], m.cdex[d2], m.eq(m.cdref[d1], m.cdref[d2]), m.gex[g], m.eq(m.fromCand[g], d1),
              m.eq(m.fromCand[g], d2),
            ]))
        }
      }
    }
    return m.or(out)
  }

  /// P4, P20: two candidates for one referent, one adopted and one still waiting. No entry can adopt both.
  static func waitingPair(_ m: Model, _ r: Resolver) -> Bit {
    var out: [Bit] = []
    for d1 in 0..<m.n {
      for d2 in 0..<m.n where d1 != d2 {
        out.append(
          m.and([
            m.cdex[d1], m.cdex[d2], m.eq(m.cdref[d1], m.cdref[d2]), m.or((0..<m.nG).map { m.eq(m.fromCand[$0], d1) }),
            m.and((0..<m.nG).map { m.ne(m.fromCand[$0], d2) }),
          ]))
      }
    }
    return m.or(out)
  }
}
