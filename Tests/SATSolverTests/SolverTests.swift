import Testing

@testable import SATSolver

struct SolverTests {
  /// Random 3-SAT instances near the threshold, each checked against every assignment.
  @Test(arguments: Array(UInt64(1)...40))
  func randomAgreesWithEnumeration(seed: UInt64) {
    var rng = SplitMix(state: seed)
    let n = 14
    let clauses = (0..<60).map { _ in
      (0..<3).map { _ in Int32.random(in: 0..<Int32(n), using: &rng) << 1 | Int32.random(in: 0...1, using: &rng) }
    }
    var solver = Solver()
    for _ in 0..<n { _ = solver.newVariable() }
    for c in clauses { solver.addClause(c) }
    let verdict = solver.solve()
    let satisfies = { (bits: Int) in
      clauses.allSatisfy { c in c.contains { l in ((bits >> Int(l >> 1)) & 1 == 1) != (l & 1 == 1) } }
    }
    let expected = (0..<(1 << n)).contains(where: satisfies)
    #expect(verdict == (expected ? .satisfiable : .unsatisfiable))
    if verdict == .satisfiable {
      let bits = (0..<n).reduce(0) { $0 | (solver.modelValue(Int32($1) << 1) == true ? 1 << $1 : 0) }
      #expect(satisfies(bits))
    }
  }

  /// n + 1 pigeons do not fit in n holes.
  @Test(arguments: [2, 3, 4, 5, 6, 7])
  func pigeonholeIsUnsatisfiable(holes: Int) {
    var solver = Solver()
    let p = (0...holes).map { _ in (0..<holes).map { _ in solver.newVariable() << 1 } }
    for row in p { solver.addClause(row) }
    for h in 0..<holes {
      for a in 0...holes {
        for b in (a + 1)..<(holes + 1) { solver.addClause([p[a][h] ^ 1, p[b][h] ^ 1]) }
      }
    }
    #expect(solver.solve() == .unsatisfiable)
  }

  struct AssumptionCase: Sendable {
    let assumptions: [Int32]
    let expected: Verdict
  }

  @Test(arguments: [
    AssumptionCase(assumptions: [], expected: .satisfiable),
    AssumptionCase(assumptions: [1], expected: .satisfiable),
    AssumptionCase(assumptions: [1, 3], expected: .unsatisfiable),
    AssumptionCase(assumptions: [0, 3], expected: .satisfiable),
  ])
  func assumptionsHoldOnlyForOneCall(_ c: AssumptionCase) {
    var solver = Solver()
    _ = solver.newVariable()
    _ = solver.newVariable()
    solver.addClause([0, 2])
    #expect(solver.solve(assuming: c.assumptions) == c.expected)
    #expect(solver.solve() == .satisfiable)
  }

  @Test func clausesAddedAfterASolveCount() {
    var solver = Solver()
    let a = solver.newVariable() << 1
    let b = solver.newVariable() << 1
    solver.addClause([a, b])
    #expect(solver.solve() == .satisfiable)
    solver.addClause([a ^ 1])
    #expect(solver.solve() == .satisfiable)
    #expect(solver.modelValue(b) == true)
    solver.addClause([b ^ 1])
    #expect(solver.solve() == .unsatisfiable)
  }

  @Test func lubySequence() {
    #expect((0..<15).map(Solver.luby) == [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8])
  }
}
