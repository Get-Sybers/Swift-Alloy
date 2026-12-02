extension Solver {
  /// Searches for a model in which every assumption holds, until the deadline.
  package mutating func solve(assuming assumptions: [Int32] = [], until deadline: ContinuousClock.Instant? = nil)
    -> Verdict
  {
    model = []
    guard consistent else { return .unsatisfiable }
    var restart = 0
    var verdict: Verdict?
    while verdict == nil {
      verdict = search(budget: Solver.luby(restart) * 100, assumptions: assumptions, deadline: deadline)
      restart += 1
    }
    backtrack(to: 0)
    return verdict ?? .unknown
  }

  /// One run between restarts; nil when the run's conflict budget is spent.
  mutating func search(budget: Int, assumptions: [Int32], deadline: ContinuousClock.Instant?) -> Verdict? {
    var spent = 0
    while true {
      let conflict = propagate()
      if conflict != Solver.noClause {
        conflicts += 1
        spent += 1
        if decisionLevel == 0 {
          consistent = false
          return .unsatisfiable
        }
        let (learnt, backtrackLevel, glue) = analyse(conflict)
        backtrack(to: backtrackLevel)
        if learnt.count == 1 {
          enqueue(learnt[0], because: Solver.noClause)
        } else {
          let c = storeClause(learnt, learnt: true, glue: glue)
          attach(c)
          bumpClause(c)
          enqueue(learnt[0], because: c)
        }
        variableIncrement /= 0.95
        clauseIncrement /= 0.999
        if conflicts & 255 == 0, let deadline, ContinuousClock.now >= deadline {
          backtrack(to: 0)
          return .unknown
        }
        continue
      }
      if spent >= budget {
        backtrack(to: 0)
        return nil
      }
      if conflicts >= nextReduction { reduceLearnts() }
      var next: Int32 = -1
      while decisionLevel < assumptions.count {
        let p = assumptions[decisionLevel]
        let v = value(p)
        if v == 1 {
          trailLimits.append(Int32(trail.count))
        } else if v == 0 {
          backtrack(to: 0)
          return .unsatisfiable
        } else {
          next = p
          break
        }
      }
      if next == -1 {
        decisions += 1
        if decisions & 4095 == 0, let deadline, ContinuousClock.now >= deadline {
          backtrack(to: 0)
          return .unknown
        }
        guard let lit = pickBranch() else {
          model = assigns
          return .satisfiable
        }
        next = lit
      }
      trailLimits.append(Int32(trail.count))
      enqueue(next, because: Solver.noClause)
    }
  }

  mutating func pickBranch() -> Int32? {
    while let v = heapRemoveMax() {
      if assigns[Int(v)] == Solver.unassigned { return v << 1 | Int32(savedPhase[Int(v)]) }
    }
    return nil
  }

  /// The Luby sequence 1, 1, 2, 1, 1, 2, 4, ... at index `i`.
  static func luby(_ i: Int) -> Int {
    var size = 1
    var seq = 0
    while size < i + 1 {
      seq += 1
      size = 2 * size + 1
    }
    var x = i
    while size - 1 != x {
      size = (size - 1) >> 1
      seq -= 1
      x %= size
    }
    return 1 << seq
  }
}
