extension Solver {
  mutating func storeClause(_ lits: [Int32], learnt: Bool, glue: Int32) -> Int32 {
    let c = Int32(clauseStart.count)
    clauseStart.append(Int32(literals.count))
    clauseSize.append(Int32(lits.count))
    clauseLearnt.append(learnt)
    clauseDeleted.append(false)
    clauseGlue.append(glue)
    clauseActivity.append(0)
    literals.append(contentsOf: lits)
    if learnt { learnts.append(c) }
    return c
  }

  mutating func attach(_ c: Int32) {
    let s = Int(clauseStart[Int(c)])
    watches[Int(literals[s] ^ 1)].append(Watcher(clause: c, blocker: literals[s + 1]))
    watches[Int(literals[s + 1] ^ 1)].append(Watcher(clause: c, blocker: literals[s]))
  }

  mutating func bumpClause(_ c: Int32) {
    clauseActivity[Int(c)] += clauseIncrement
    if clauseActivity[Int(c)] > 1e20 {
      for l in learnts { clauseActivity[Int(l)] *= 1e-20 }
      clauseIncrement *= 1e-20
    }
  }

  func locked(_ c: Int32) -> Bool {
    let first = literals[Int(clauseStart[Int(c)])]
    return reason[Int(first >> 1)] == c && value(first) == 1
  }

  /// Deletes the less useful half of the learnt clauses: those of high glue first, then those of low activity.
  /// Clauses of glue 2 or less, and the reasons on the trail, stay.
  mutating func reduceLearnts() {
    reductions += 1
    nextReduction = conflicts + 2000 + 300 * reductions
    let candidates = learnts.filter { clauseGlue[Int($0)] > 2 && !locked($0) }.sorted {
      clauseGlue[Int($0)] != clauseGlue[Int($1)]
        ? clauseGlue[Int($0)] > clauseGlue[Int($1)] : clauseActivity[Int($0)] < clauseActivity[Int($1)]
    }
    for c in candidates.prefix(candidates.count / 2) {
      clauseDeleted[Int(c)] = true
      deletedLiterals += Int(clauseSize[Int(c)])
    }
    learnts.removeAll { clauseDeleted[Int($0)] }
    if deletedLiterals * 2 > literals.count { compact() } else { pruneWatches() }
  }

  mutating func pruneWatches() {
    for i in watches.indices { watches[i].removeAll { clauseDeleted[Int($0.clause)] } }
  }

  /// Renumbers the live clauses into fresh storage and rebuilds the watch lists and the reasons.
  mutating func compact() {
    var renumbered = [Int32](repeating: Solver.noClause, count: clauseStart.count)
    var newLiterals: [Int32] = []
    newLiterals.reserveCapacity(literals.count - deletedLiterals)
    var newStart: [Int32] = []
    var newSize: [Int32] = []
    var newLearnt: [Bool] = []
    var newGlue: [Int32] = []
    var newActivity: [Float] = []
    for c in clauseStart.indices where !clauseDeleted[c] {
      renumbered[c] = Int32(newStart.count)
      newStart.append(Int32(newLiterals.count))
      newSize.append(clauseSize[c])
      newLearnt.append(clauseLearnt[c])
      newGlue.append(clauseGlue[c])
      newActivity.append(clauseActivity[c])
      let s = Int(clauseStart[c])
      newLiterals.append(contentsOf: literals[s..<(s + Int(clauseSize[c]))])
    }
    for v in reason.indices where reason[v] != Solver.noClause { reason[v] = renumbered[Int(reason[v])] }
    learnts = learnts.map { renumbered[Int($0)] }
    literals = newLiterals
    clauseStart = newStart
    clauseSize = newSize
    clauseLearnt = newLearnt
    clauseGlue = newGlue
    clauseActivity = newActivity
    clauseDeleted = [Bool](repeating: false, count: newStart.count)
    deletedLiterals = 0
    for i in watches.indices { watches[i].removeAll(keepingCapacity: true) }
    for c in clauseStart.indices { attach(Int32(c)) }
  }
}
