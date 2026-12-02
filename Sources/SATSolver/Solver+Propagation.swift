extension Solver {
  /// Unit propagation over two watched literals. Returns the clause in conflict, or `noClause`.
  mutating func propagate() -> Int32 {
    var conflict = Solver.noClause
    while propagationHead < trail.count {
      let p = trail[propagationHead]
      propagationHead += 1
      propagations += 1
      let falseLit = p ^ 1
      var list: [Watcher] = []
      swap(&list, &watches[Int(p)])
      let n = list.count
      var i = 0
      var j = 0
      while i < n {
        let w = list[i]
        if value(w.blocker) == 1 {
          list[j] = w
          i += 1
          j += 1
          continue
        }
        let c = w.clause
        let s = Int(clauseStart[Int(c)])
        if literals[s] == falseLit {
          literals[s] = literals[s + 1]
          literals[s + 1] = falseLit
        }
        i += 1
        let first = literals[s]
        let moved = Watcher(clause: c, blocker: first)
        if first != w.blocker && value(first) == 1 {
          list[j] = moved
          j += 1
          continue
        }
        let end = s + Int(clauseSize[Int(c)])
        var k = s + 2
        var found = false
        while k < end {
          let l = literals[k]
          if value(l) != 0 {
            literals[s + 1] = l
            literals[k] = falseLit
            watches[Int(l ^ 1)].append(moved)
            found = true
            break
          }
          k += 1
        }
        if found { continue }
        list[j] = moved
        j += 1
        if value(first) == 0 {
          conflict = c
          propagationHead = trail.count
          while i < n {
            list[j] = list[i]
            i += 1
            j += 1
          }
        } else {
          enqueue(first, because: c)
        }
      }
      list.removeLast(n - j)
      swap(&list, &watches[Int(p)])
      if conflict != Solver.noClause { break }
    }
    return conflict
  }
}
