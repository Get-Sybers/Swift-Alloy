extension Solver {
  /// First-UIP conflict analysis with recursive minimisation. The asserting literal is first in the learnt clause,
  /// and a literal of the level to go back to is second.
  mutating func analyse(_ conflict: Int32) -> (learnt: [Int32], backtrackLevel: Int, glue: Int32) {
    var learnt: [Int32] = [0]
    var pathCount = 0
    var p: Int32 = -1
    var index = trail.count - 1
    var c = conflict
    let current = Int32(decisionLevel)
    repeat {
      if clauseLearnt[Int(c)] { bumpClause(c) }
      let s = Int(clauseStart[Int(c)])
      let end = s + Int(clauseSize[Int(c)])
      var k = p == -1 ? s : s + 1
      while k < end {
        let q = literals[k]
        let v = Int(q >> 1)
        if seen[v] == 0 && level[v] > 0 {
          bumpVariable(Int32(v))
          seen[v] = 1
          if level[v] >= current {
            pathCount += 1
          } else {
            learnt.append(q)
          }
        }
        k += 1
      }
      while seen[Int(trail[index] >> 1)] == 0 { index -= 1 }
      p = trail[index]
      index -= 1
      c = reason[Int(p >> 1)]
      seen[Int(p >> 1)] = 0
      pathCount -= 1
    } while pathCount > 0
    learnt[0] = p ^ 1

    toClear = learnt
    var levels: UInt32 = 0
    for l in learnt.dropFirst() { levels |= abstractLevel(Int(l >> 1)) }
    var j = 1
    for i in 1..<learnt.count {
      let l = learnt[i]
      if reason[Int(l >> 1)] == Solver.noClause || !redundant(l, levels) {
        learnt[j] = l
        j += 1
      }
    }
    learnt.removeLast(learnt.count - j)
    for l in toClear { seen[Int(l >> 1)] = 0 }

    var backtrackLevel = 0
    if learnt.count > 1 {
      var best = 1
      for i in 2..<learnt.count where level[Int(learnt[i] >> 1)] > level[Int(learnt[best] >> 1)] { best = i }
      learnt.swapAt(1, best)
      backtrackLevel = Int(level[Int(learnt[1] >> 1)])
    }
    return (learnt, backtrackLevel, glue(of: learnt))
  }

  func abstractLevel(_ v: Int) -> UInt32 { 1 << UInt32(level[v] & 31) }

  /// Whether a literal of the learnt clause follows from the others through the reasons on the trail.
  mutating func redundant(_ lit: Int32, _ levels: UInt32) -> Bool {
    var stack: [Int32] = [lit]
    let top = toClear.count
    while let q = stack.popLast() {
      let c = reason[Int(q >> 1)]
      let s = Int(clauseStart[Int(c)])
      let end = s + Int(clauseSize[Int(c)])
      var k = s + 1
      while k < end {
        let l = literals[k]
        let v = Int(l >> 1)
        if seen[v] == 0 && level[v] > 0 {
          if reason[v] != Solver.noClause && (abstractLevel(v) & levels) != 0 {
            seen[v] = 1
            stack.append(l)
            toClear.append(l)
          } else {
            for x in toClear[top...] { seen[Int(x >> 1)] = 0 }
            toClear.removeSubrange(top...)
            return false
          }
        }
        k += 1
      }
    }
    return true
  }

  /// The number of decision levels among a clause's literals.
  mutating func glue(of clause: [Int32]) -> Int32 {
    stamp += 1
    if levelStamp.count <= decisionLevel { levelStamp.append(contentsOf: repeatElement(0, count: decisionLevel + 1)) }
    var count: Int32 = 0
    for l in clause {
      let lv = Int(level[Int(l >> 1)])
      if levelStamp[lv] != stamp {
        levelStamp[lv] = stamp
        count += 1
      }
    }
    return count
  }
}
