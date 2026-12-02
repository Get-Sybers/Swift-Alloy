package import SATSolver

/// A circuit given to the SAT solver: the cone of each term that is required or asked about is encoded once, by
/// Tseitin's method, so terms can be added between calls to `solve`.
package final class Problem {
  package let circuit: Circuit
  package private(set) var solver = Solver()
  var variable: [Int32] = []
  var groupsEncoded = 0
  var trueLiteral: Int32 = -1
  var evaluated: [Bool] = []
  var evaluatedCount = -1

  package init(_ circuit: Circuit) { self.circuit = circuit }

  /// Requires the term to hold. A top-level conjunction is split, and a top-level disjunction becomes one clause.
  package func require(_ b: Bit) {
    encodeGroups()
    var stack = [b]
    while let x = stack.popLast() {
      if x == .true { continue }
      if x == .false {
        solver.addClause([])
        continue
      }
      let n = Int(x.node)
      if circuit.kinds[n] == .and {
        let ops = operands(of: n)
        if !x.negated {
          stack.append(contentsOf: ops.map { Bit(raw: $0) })
        } else {
          solver.addClause(ops.map { literal(!Bit(raw: $0)) })
        }
        continue
      }
      solver.addClause([literal(x)])
    }
  }

  /// The SAT literal of a term, encoding its cone first.
  package func literal(_ b: Bit) -> Int32 {
    if b.isConstant {
      if trueLiteral < 0 {
        trueLiteral = solver.newVariable() << 1
        solver.addClause([trueLiteral])
      }
      return b.negated ? trueLiteral ^ 1 : trueLiteral
    }
    encode(b.node)
    return variable[Int(b.node)] << 1 | (b.negated ? 1 : 0)
  }

  package func solve(assuming assumptions: [Bit] = [], until deadline: ContinuousClock.Instant? = nil) -> Verdict {
    encodeGroups()
    let lits = assumptions.map { literal($0) }
    evaluatedCount = -1
    return solver.solve(assuming: lits, until: deadline)
  }

  package func value(_ b: Bit) -> Bool {
    if evaluatedCount != circuit.nodeCount { evaluate() }
    return evaluated[Int(b.node)] != b.negated
  }

  package func value(_ t: IntTerm) -> Int {
    for (v, b) in zip(t.values, t.bits) where value(b) { return v }
    return t.values.first ?? 0
  }

  func operands(of n: Int) -> ArraySlice<Int32> {
    let s = Int(circuit.firstOperand[n])
    return circuit.operands[s..<(s + Int(circuit.operandCount[n]))]
  }

  func encodeGroups() {
    while groupsEncoded < circuit.exactlyOne.count {
      let lits = circuit.exactlyOne[groupsEncoded].map { literal($0) }
      solver.addClause(lits)
      for i in lits.indices {
        for j in (i + 1)..<lits.count { solver.addClause([lits[i] ^ 1, lits[j] ^ 1]) }
      }
      groupsEncoded += 1
    }
  }

  func encode(_ root: Int32) {
    if variable.count < circuit.nodeCount {
      variable.append(contentsOf: repeatElement(-1, count: circuit.nodeCount - variable.count))
    }
    guard variable[Int(root)] < 0 else { return }
    var cone: [Int32] = []
    var stack = [root]
    variable[Int(root)] = -2
    while let n = stack.popLast() {
      cone.append(n)
      for op in operands(of: Int(n)) {
        let m = Int(op >> 1)
        if m != 0 && variable[m] == -1 {
          variable[m] = -2
          stack.append(Int32(m))
        }
      }
    }
    cone.sort()
    for n in cone { variable[Int(n)] = solver.newVariable() }
    for n in cone {
      let y = variable[Int(n)] << 1
      let ops = operands(of: Int(n)).map { variable[Int($0 >> 1)] << 1 | ($0 & 1) }
      switch circuit.kinds[Int(n)] {
      case .and:
        for x in ops { solver.addClause([y ^ 1, x]) }
        solver.addClause([y] + ops.map { $0 ^ 1 })
      case .ite:
        let c = ops[0]
        let t = ops[1]
        let e = ops[2]
        solver.addClause([y ^ 1, c ^ 1, t])
        solver.addClause([y ^ 1, c, e])
        solver.addClause([y, c ^ 1, t ^ 1])
        solver.addClause([y, c, e ^ 1])
        solver.addClause([y ^ 1, t, e])
        solver.addClause([y, t ^ 1, e ^ 1])
      case .input, .constant:
        break
      }
    }
  }

  /// The value of every node under the last model; inputs outside the encoded cones are false.
  func evaluate() {
    let count = circuit.nodeCount
    evaluated = [Bool](repeating: false, count: count)
    evaluated[0] = true
    for n in 1..<count {
      switch circuit.kinds[n] {
      case .input:
        let v = n < variable.count ? variable[n] : -1
        evaluated[n] = v >= 0 && solver.modelValue(v << 1) == true
      case .and:
        evaluated[n] = operands(of: n).allSatisfy { evaluated[Int($0 >> 1)] != ($0 & 1 == 1) }
      case .ite:
        let ops = Array(operands(of: n))
        let pick = evaluated[Int(ops[0] >> 1)] != (ops[0] & 1 == 1) ? ops[1] : ops[2]
        evaluated[n] = evaluated[Int(pick >> 1)] != (pick & 1 == 1)
      case .constant:
        evaluated[n] = true
      }
    }
    evaluatedCount = count
  }
}
