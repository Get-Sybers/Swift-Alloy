import Circuits
import SATSolver

/// Builds the world of one check at one scope and gives it to the solver, under a deadline.
enum Checker {
  struct Outcome: Sendable {
    let verdict: String
    let buildTime: Double
    let solveTime: Double
    let dump: String?
  }

  static func run(_ spec: CheckSpec, scope: Int, mut: Set<String>, skip: Set<String>, deadline: ContinuousClock.Instant)
    -> Outcome
  {
    let clock = ContinuousClock()
    let start = clock.now
    let m = Model(scope, mut: mut, skip: skip)
    let r = Resolver(m)
    let violation = spec.builder(m, r)
    let lemmas = spec.lemmas?(m, r) ?? []
    let p = Problem(m.cx)
    for d in m.dom { p.require(d) }
    if !spec.noFacts {
      for f in m.facts() { p.require(f) }
    }
    let built = clock.now
    let buildTime = (built - start).seconds
    for lemma in lemmas {
      let proved = p.solve(assuming: [!lemma], until: deadline)
      guard proved == .unsatisfiable else {
        return Outcome(
          verdict: "unknown", buildTime: buildTime, solveTime: (clock.now - built).seconds,
          dump: "a lemma was not proved")
      }
      p.require(lemma)
    }
    p.require(violation)
    let verdict = p.solve(until: deadline)
    let solveTime = (clock.now - built).seconds
    return Outcome(
      verdict: verdict.z3Name, buildTime: buildTime, solveTime: solveTime,
      dump: verdict == .satisfiable ? m.dump(p, r) : nil)
  }

  /// A world with a character, a key, a group, a place, a plot-event, a membership and an analytic exists.
  static func consistency(scope: Int, deadline: ContinuousClock.Instant) -> Outcome {
    let spec = CheckSpec(name: "consistency", principle: "") { m, _ in
      m.and([m.or(m.gex), m.or(m.cex), m.or(m.kex), m.or(m.pex), m.or(m.eex), m.or(m.L(.member).ex), m.or(m.aex)])
    }
    let outcome = run(spec, scope: scope, mut: [], skip: [], deadline: deadline)
    return Outcome(verdict: outcome.verdict, buildTime: outcome.buildTime, solveTime: outcome.solveTime, dump: nil)
  }

  /// P30: two worlds that differ only in one absent link; the answer differs. Read as 'no', the first world's answer
  /// stands; read as 'not known', the second world is a completion that changes it.
  static func p30(_ kind: LinkKind, scope: Int, deadline: ContinuousClock.Instant) -> Outcome {
    let clock = ContinuousClock()
    let start = clock.now
    let cx = Circuit()
    let ma = Model(scope, circuit: cx, prefix: "A_")
    let mb = Model(scope, circuit: cx, prefix: "B_")
    let ra = Resolver(ma)
    let rb = Resolver(mb)
    let p = Problem(cx)
    for x in ma.dom + ma.facts() + mb.dom + mb.facts() { p.require(x) }
    let exA = ma.L(kind).ex[0]
    let exB = mb.L(kind).ex[0]
    for (va, vb) in zip(ma.vars, mb.vars) {
      switch (va, vb) {
      case (.bit(_, let a), .bit(_, let b)) where a != exA: p.require(cx.iff(a, b))
      case (.integer(_, let a), .integer(_, let b)): p.require(cx.eq(a, b))
      default: break
      }
    }
    p.require(!exA)
    p.require(exB)
    p.require(Assertions.differ(ma, ra.record(), rb.record()))
    let built = clock.now
    let verdict = p.solve(until: deadline)
    let solveTime = (clock.now - built).seconds
    var dump: String?
    if verdict == .satisfiable {
      dump =
        "  world A (the link is absent: read as 'no'):\n" + ma.dump(p, ra)
        + "\n  world B (the link is present: a completion):\n" + mb.dump(p, rb)
    }
    return Outcome(verdict: verdict.z3Name, buildTime: (built - start).seconds, solveTime: solveTime, dump: dump)
  }
}
