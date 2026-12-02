import Circuits

/// The assertions, each as a violation: a model of it is a counterexample. Names and readings follow the Z3 version.
enum Assertions {
  static func closureCycle(_ m: Model, _ adj: [[Bit]], _ exists: [Bit]) -> Bit {
    let count = adj.count
    var t = adj
    for _ in 0..<count {
      let previous = t
      t = (0..<count).map { y in
        (0..<count).map { x in m.or([previous[y][x], m.or((0..<count).map { z in m.and([previous[y][z], adj[z][x]]) })]) }
      }
    }
    return m.or((0..<count).map { m.and([exists[$0], t[$0][$0]]) })
  }

  static func pointerAdjacency(_ m: Model, _ par: [IntTerm], _ count: Int) -> [[Bit]] {
    par.map { p in (0..<count).map { m.eq(p, $0) } }
  }

  static func chosenCands(_ r: Resolver) -> [(String, PathCandidate)] {
    r.order.flatMap { name in r.decision(name).cands.map { (name, $0) } }
  }

  /// P8: cultures, factions, places and plot-events each form a hierarchy with no cycle.
  static func noCycles(_ m: Model, _ r: Resolver) -> Bit {
    m.or([
      closureCycle(m, pointerAdjacency(m, m.gp, m.nG), m.gex), closureCycle(m, pointerAdjacency(m, m.pp, m.n), m.pex),
      closureCycle(m, pointerAdjacency(m, m.epe, m.n), m.eex),
    ])
  }

  /// The other relations the build says have no circles: lexicon extends, analytic dependencies, parentage, splinters.
  static func noCyclesOther(_ m: Model, _ r: Resolver) -> Bit {
    let n = m.n
    let lp = m.L(.parent)
    let ls = m.L(.splinter)
    let par = (0..<n).map { a in
      (0..<n).map { b in m.or((0..<n).map { i in m.and([lp.ex[i], m.eq(lp.frm[i], a), m.eq(lp.tgt[i], b)]) }) }
    }
    let spl = (0..<m.nG).map { a in
      (0..<m.nG).map { b in m.or((0..<n).map { i in m.and([ls.ex[i], m.eq(ls.frm[i], a), m.eq(ls.tgt[i], b)]) }) }
    }
    return m.or([
      closureCycle(m, pointerAdjacency(m, m.lext, n), m.lex), closureCycle(m, m.dep, m.aex),
      closureCycle(m, par, m.cex), closureCycle(m, spl, m.gex),
    ])
  }

  /// The walk's own edges (structural parent or splinter source) have no cycle, with ADDED_walk_terminates off.
  static func noCyclesCombined(_ m: Model, _ r: Resolver) -> Bit {
    let v = m.full
    let ls = m.L(.splinter)
    let standSplinter = v.stand[.splinter] ?? []
    let adj = (0..<m.nG).map { g in
      (0..<m.nG).map { x in
        m.or(
          [m.eq(v.tp[g], x)]
            + (0..<m.n).map { j in m.and([standSplinter[j], m.eq(ls.frm[j], g), m.eq(ls.tgt[j], x)]) })
      }
    }
    return closureCycle(m, adj, m.gex)
  }

  /// P9, local form: no step of the walk goes from an affiliate to its parent.
  static func affiliateTakesNothing(_ m: Model, _ r: Resolver) -> Bit {
    let v = r.v
    return m.or(
      (0..<m.nG).flatMap { g in
        (0..<m.n).map { k in m.and([m.gex[g], m.aff[g], m.ge(v.nxt[g][k], 0), m.eq(v.nxt[g][k], m.gp[g])]) }
      })
  }

  /// P9, global form: an answer is never from a group above an affiliate that the path started at or passed through.
  static func affiliateGlobal(_ m: Model, _ r: Resolver) -> Bit {
    let v = r.v
    let nG = m.nG
    return m.or(
      chosenCands(r).map { name, c in
        let s = c.s
        let h = c.at
        let crossing = m.or(
          (0..<nG).map { a in
            m.and([
              m.aff[a], m.m2(v.prc, s, a), m.sel(h, (0..<nG).map { v.prc[a][$0] }, false), m.ne(h, a),
            ])
          })
        return m.and([r.chosen[name] ?? .false, c.top, m.ne(h, s), m.m2(v.prc, s, h), crossing])
      })
  }

  /// P9, local form: every step of the walk is a structural parent edge or a splinter edge that lists the key.
  static func splinterCarriesOnlyListed(_ m: Model, _ r: Resolver) -> Bit {
    let v = r.v
    let ls = m.L(.splinter)
    let standSplinter = v.stand[.splinter] ?? []
    var out: [Bit] = []
    for g in 0..<m.nG {
      for k in 0..<m.n {
        let nx = v.nxt[g][k]
        let listed = m.or(
          (0..<m.n).map { j in m.and([standSplinter[j], m.eq(ls.frm[j], g), m.eq(ls.tgt[j], nx), ls.sk[j][k]]) })
        out.append(
          m.and([m.gex[g], m.ge(nx, 0), m.not(m.and([m.eq(nx, m.gp[g]), m.not(m.aff[g])])), m.not(listed)]))
      }
    }
    return m.or(out)
  }

  /// P12: a feigned membership passes no inward value.
  static func feignedPassesNoValue(_ m: Model, _ r: Resolver) -> Bit {
    let lm = m.L(.member)
    return m.or(
      (r.rungs["membership"] ?? []).map { c in
        m.and([r.chosen["membership"] ?? .false, c.top, m.eq(lm.standing[c.i], Code.feigned), m.eq(r.face, 0)])
      })
  }

  /// P12: a projected membership passes no trait, inward or outward.
  static func projectedPassesNothing(_ m: Model, _ r: Resolver) -> Bit {
    let lm = m.L(.member)
    return m.or(
      (r.rungs["membership"] ?? []).map { c in
        m.and([r.chosen["membership"] ?? .false, c.top, m.eq(lm.hold[c.i], Code.projected)])
      })
  }

  /// P12: a group trait passes through no membership and answers no question as a value.
  static func groupTraitNeverInherited(_ m: Model, _ r: Resolver) -> Bit {
    m.and([
      m.eq(r.scope, 1),
      m.or([
        m.and([m.or([m.eq(r.out, Code.outValue), m.eq(r.out, Code.outConflict)]), m.ne(r.step, Code.stepOverride)]),
        m.or((r.rungs["membership"] ?? []).map(\.alive)), m.or(chosenCands(r).map { $0.1.top }),
      ]),
    ])
  }

  /// P13: no lower rung answers while a higher rung holds a surviving value.
  static func noLowerRungOverHigher(_ m: Model, _ r: Resolver) -> Bit {
    let rungs = Resolver.order
    var out = [m.and([m.gt(r.ovr, 0), m.ne(r.step, Code.stepOverride)])]
    for a in rungs.indices {
      let any = r.decision(rungs[a]).any
      for b in (a + 1)..<rungs.count {
        out.append(m.and([m.not(r.shortcut), any, m.eq(r.step, Code.step[rungs[b]] ?? Code.stepNone)]))
      }
      out.append(m.and([m.not(r.shortcut), any, m.eq(r.step, Code.stepDefault)]))
      out.append(m.and([m.not(r.shortcut), any, m.eq(r.out, Code.outUnknown)]))
    }
    return m.or(out)
  }

  /// P14: the answer never comes from a group that has a finer standing group in the hierarchy `ah`.
  static func nothingPreemptedByCoarser(_ ah: String) -> @Sendable (Model, Resolver) -> Bit {
    { m, r in
      let h = ah == "TR" ? r.v.trc : r.v.prc
      var out: [Bit] = []
      for (name, c) in chosenCands(r) {
        for d in r.decision(name).cands {
          let finer = m.and([m.ne(d.at, c.at), m.m2(h, d.at, c.at)])
          out.append(m.and([r.chosen[name] ?? .false, c.top, d.std, finer]))
        }
      }
      return m.or(out)
    }
  }

  /// P15: a conflict is reported exactly when two undominated survivors differ, and then their ranks are equal.
  static func conflictOnlyAtEqualRank(_ m: Model, _ r: Resolver) -> Bit {
    var out: [Bit] = []
    for name in r.order {
      let cs = r.decision(name).cands
      let und = cs.map { c in m.and([c.surv, m.and(cs.map { d in m.not(m.and([d.surv, m.lt(d.rank, c.rank)])) })]) }
      var pairs: [Bit] = []
      for a in cs.indices {
        for b in (a + 1)..<cs.count { pairs.append(m.and([und[a], und[b], m.ne(cs[a].stmt, cs[b].stmt)])) }
      }
      let chosen = r.chosen[name] ?? .false
      out.append(
        m.and([
          m.eq(r.step, Code.step[name] ?? Code.stepNone), chosen,
          m.cx.xor(m.eq(r.out, Code.outConflict), m.or(pairs)),
        ]))
      out.append(
        m.and([chosen, m.or(cs.flatMap { c in cs.map { d in m.and([c.top, d.top, m.ne(c.rank, d.rank)]) } })]))
    }
    return m.or(out)
  }

  /// P16: each path of each rung that was looked at is used or set aside for exactly one stated reason.
  static func accounting(_ m: Model, _ r: Resolver, strong: Bool = false, drop: String? = nil) -> Bit {
    var out: [Bit] = []
    for name in r.order {
      let considered = strong ? Bit.true : (r.considered[name] ?? .false)
      for c in r.decision(name).cands {
        var rs = c.reasons
        rs.append(("none", c.none))
        rs.append(("excluded", c.exc))
        rs.append(("preempted", c.pre))
        rs.append(("outranked", c.outranked))
        rs.removeAll { $0.0 == drop }
        let used = m.and([considered, c.top])
        let present = m.and([m.or([c.alive] + c.reasons.map(\.1)), m.not(r.shortcut)])
        let items = [used] + rs.map(\.1)
        var two: [Bit] = []
        for a in items.indices {
          for b in (a + 1)..<items.count { two.append(m.and([items[a], items[b]])) }
        }
        out.append(m.and([considered, present, m.or([m.not(m.or(items)), m.or(two)])]))
      }
    }
    return m.or(out)
  }

  static func everyPathAccounted(_ m: Model, _ r: Resolver) -> Bit {
    accounting(m, r, drop: m.mut.contains("drop_pre") ? "preempted" : nil)
  }

  /// Lemma for P16: a rung that is looked at and has a surviving value is the rung that answers.
  static func rungAnswersWhenLookedAt(_ m: Model, _ r: Resolver) -> Bit {
    m.or(
      r.order.map { name in
        m.and([r.considered[name] ?? .false, r.decision(name).any, m.not(r.chosen[name] ?? .false)])
      } + [
        m.and([
          m.not(r.shortcut), m.and(r.order.map { m.not(r.decision($0).any) }), m.ne(r.step, Code.stepDefault),
          m.ne(r.step, Code.stepNone),
        ])
      ])
  }

  /// The stronger reading of P16: lower rungs that were never looked at are also paths 'not used'.
  static func everyPathAccountedStrong(_ m: Model, _ r: Resolver) -> Bit {
    var out: [Bit] = []
    for name in r.order {
      let later = m.not(r.considered[name] ?? .false)
      for c in r.decision(name).cands {
        let reported = m.or(
          c.reasons.map(\.1) + [c.none, c.exc, c.pre, c.outranked, m.and([r.chosen[name] ?? .false, c.top])])
        out.append(m.and([later, m.not(r.shortcut), m.or([c.alive] + c.reasons.map(\.1)), m.not(reported)]))
      }
    }
    return m.or(out)
  }

  /// P19: every entry is the writer's; every finding is the engine's.
  static func engineNeverWritesWriterEntriesMaker(_ m: Model, _ r: Resolver) -> Bit {
    let pairs: [(Bit, IntTerm)] =
      Array(zip(m.gex, m.gmk)) + Array(zip(m.cex, m.cmk)) + Array(zip(m.pex, m.pmk)) + Array(zip(m.eex, m.emk))
      + Array(zip(m.tex, m.tmk)) + Array(zip(m.lex, m.lmk))
    let entries = pairs.map { m.and([$0.0, m.ne($0.1, Code.writer)]) }
    let findings =
      zip(m.aex, m.amk).map { m.and([$0.0, m.ne($0.1, Code.engine)]) }
      + zip(m.clex, m.clmk).map { m.and([$0.0, m.ne($0.1, Code.engine)]) }
      + zip(m.cdex, m.cdmk).map { m.and([$0.0, m.ne($0.1, Code.engine)]) }
    return m.or(entries + findings)
  }

  /// P19, P20: a value in a writer's entry that came from the text or by inference names the finding it was adopted from.
  static func engineNeverWritesWriterEntriesTrace(_ m: Model, _ r: Resolver) -> Bit {
    var out: [Bit] = []
    for g in 0..<m.nG {
      out.append(m.and([m.gex[g], m.eq(m.esrc[g], Code.sourceText), m.eq(m.fromCand[g], -1)]))
      for k in 0..<m.n {
        out.append(
          m.and([
            m.decl[g][k], m.or([m.eq(m.dsrc[g][k], Code.sourceText), m.eq(m.dsrc[g][k], Code.sourceInferred)]),
            m.eq(m.dclaim[g][k], -1),
          ]))
      }
    }
    return m.or(out)
  }

  /// P20: a finding is adopted at most once, and an adoption keeps the finding's source, analytic and value.
  static func adoptedOnce(_ m: Model, _ r: Resolver) -> Bit {
    let n = m.n
    let nG = m.nG
    var out: [Bit] = []
    for c in 0..<n {
      let ad = (0..<nG).flatMap { g in (0..<n).map { k in m.eq(m.dclaim[g][k], c) } }
      for a in ad.indices {
        for b in (a + 1)..<ad.count { out.append(m.and([ad[a], ad[b]])) }
      }
      let ads = (0..<nG).map { m.eq(m.fromCand[$0], c) }
      for a in 0..<nG {
        for b in (a + 1)..<nG { out.append(m.and([ads[a], ads[b]])) }
      }
    }
    for kind in [LinkKind.member, .denies, .resides, .takes] {
      let lv = m.L(kind)
      for i in 0..<n {
        for a in 0..<n {
          for b in (a + 1)..<n { out.append(m.and([m.eq(lv.adopts[a], i), m.eq(lv.adopts[b], i)])) }
        }
      }
    }
    for g in 0..<nG {
      for k in 0..<n {
        let dc = m.dclaim[g][k]
        out.append(
          m.and([
            m.ge(dc, 0),
            m.or([
              m.ne(m.sel(dc, m.clsrc, -1), m.dsrc[g][k]), m.ne(m.sel(dc, m.clan, -2), m.dan[g][k]),
              m.and([m.ne(m.sel(dc, m.clval, -1), m.val[g][k]), m.not(m.own[g][k])]),
            ]),
          ]))
      }
      out.append(
        m.and([
          m.ge(m.fromCand[g], 0),
          m.or([
            m.ne(m.sel(m.fromCand[g], m.cdsrc, -1), m.esrc[g]), m.ne(m.sel(m.fromCand[g], m.cdan, -2), m.ean[g]),
          ]),
        ]))
    }
    return m.or(out)
  }

  /// P22: an engine link from a failing analytic, or a revoked one, enters no path and no denial.
  static func failingFindingNeverCounts(_ m: Model, _ r: Resolver) -> Bit {
    let v = r.v
    let n = m.n
    let lr = m.L(.resides)
    let standResides = v.stand[.resides] ?? []
    let counted: [(LinkKind, [Bit])] = [
      (.member, (r.rungs["membership"] ?? []).map(\.alive)),
      (.denies, r.act),
      (.resides, (0..<n).map { i in m.and([standResides[i], m.eq(lr.frm[i], m.q.c)]) }),
    ]
    var out: [Bit] = []
    for (kind, list) in counted {
      let lv = m.L(kind)
      for i in 0..<n {
        let bad = m.and([
          m.eq(lv.mk[i], Code.engine),
          m.or([m.eq(lv.an[i], -1), m.not(m.sel(lv.an[i], v.usable, false)), lv.rev[i]]),
        ])
        out.append(m.and([list[i], bad]))
      }
    }
    return m.or(out)
  }

  /// P29: unknown exactly when no rung gives a value; a value always comes from something declared.
  static func unknownNeverFilled(_ m: Model, _ r: Resolver) -> Bit {
    let worldDeclares = m.sel(m.q.k, m.wdecl, false)
    let anything = m.or([m.gt(r.ovr, 0), m.or(r.order.map { r.decision($0).any }), worldDeclares])
    var gaps = [
      m.and([m.eq(r.out, Code.outUnknown), r.kdecl, m.eq(r.scope, 0), m.eq(r.ovr, 0), anything]),
      m.and([m.or([m.eq(r.out, Code.outValue), m.eq(r.out, Code.outConflict)]), m.not(anything)]),
    ]
    for name in r.order {
      for c in r.decision(name).cands {
        gaps.append(m.and([r.chosen[name] ?? .false, c.top, m.not(m.sel(c.at, r.declq, false))]))
      }
    }
    gaps.append(m.and([m.eq(r.step, Code.stepDefault), m.not(worldDeclares)]))
    return m.or(gaps)
  }

  /// Lemma: where the walk finds a value, the group it stops at declares the key.
  static func walkLemmas(_ m: Model, _ r: Resolver) -> [Bit] {
    let v = r.v
    let (ov, _, at) = v.walk()
    return (0..<m.nG).flatMap { g in
      (0..<m.n).map { k in m.implies(ov[g][k], m.sel(at[g][k], (0..<m.nG).map { v.decl[$0][k] }, false)) }
    }
  }

  static func differ(_ m: Model, _ a: [Term], _ b: [Term]) -> Bit {
    m.or(
      zip(a, b).map { x, y in
        switch (x, y) {
        case (.bit(let p), .bit(let q)): m.cx.xor(p, q)
        case (.integer(let p), .integer(let q)): m.ne(p, q)
        default: Bit.true
        }
      })
  }

  /// P25: a difference between the answer on every value and the answer on the writer's own word, as the answer record
  /// carries it (outcome, rung, values with their groups), is one the source check reports.
  static func sourceCheck(_ m: Model, _ r: Resolver) -> Bit {
    let own = Resolver(m, view: View(m, own: true))
    let reported = differ(m, r.summary(), own.summary())
    return m.and([differ(m, r.record(), own.record()), m.not(reported)])
  }

  /// P25: a difference between the two answers implies a text or inferred object exists to blame.
  static func sourceCheckTrace(_ m: Model, _ r: Resolver) -> Bit {
    let own = Resolver(m, view: View(m, own: true))
    var blame: [Bit] = []
    for kind in [LinkKind.member, .denies, .resides] {
      let lv = m.L(kind)
      for i in 0..<m.n {
        blame.append(
          m.and([lv.ex[i], m.or([m.eq(lv.src[i], Code.sourceText), m.eq(lv.src[i], Code.sourceInferred)])]))
      }
    }
    blame += (0..<m.nG).map { m.and([m.gex[$0], m.eq(m.esrc[$0], Code.sourceText)]) }
    for g in 0..<m.nG {
      for k in 0..<m.n {
        blame.append(
          m.and([
            m.decl[g][k], m.or([m.eq(m.dsrc[g][k], Code.sourceText), m.eq(m.dsrc[g][k], Code.sourceInferred)]),
          ]))
      }
    }
    return m.and([differ(m, r.record(), own.record()), m.not(m.or(blame))])
  }
}
