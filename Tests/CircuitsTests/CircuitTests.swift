import SATSolver
import Testing

@testable import Circuits

struct CircuitTests {
  struct IntegerCase: Sendable {
    let name: String
    let low: Int
    let high: Int
  }

  /// Every pair of values of two integers: each operation holds in the solver exactly when it holds on the numbers.
  @Test(arguments: [
    IntegerCase(name: "small", low: -1, high: 2),
    IntegerCase(name: "wide", low: 0, high: 5),
  ])
  func integerOperationsMatchArithmetic(_ c: IntegerCase) {
    for x in c.low...c.high {
      for y in c.low...c.high {
        let circuit = Circuit()
        let a = circuit.integer(c.low, c.high)
        let b = circuit.integer(c.low, c.high)
        let sum = circuit.add(a, b)
        let picked = circuit.select(a, [circuit.constant(7), circuit.constant(9)], circuit.constant(-3))
        let problem = Problem(circuit)
        #expect(problem.solve(assuming: [a.bit(x), b.bit(y)]) == .satisfiable)
        #expect(problem.value(circuit.lt(a, b)) == (x < y))
        #expect(problem.value(circuit.le(a, b)) == (x <= y))
        #expect(problem.value(circuit.eq(a, b)) == (x == y))
        #expect(problem.value(sum) == x + y)
        #expect(problem.value(picked) == (x == 0 ? 7 : x == 1 ? 9 : -3))
        #expect(problem.value(circuit.ite(circuit.lt(a, b), a, b)) == min(x, y))
      }
    }
  }

  /// Random formulas over a few inputs: the solver finds a model exactly when one exists.
  @Test(arguments: Array(UInt64(1)...30))
  func randomFormulasAgreeWithEnumeration(seed: UInt64) {
    var rng = SplitMix(state: seed)
    let circuit = Circuit()
    let inputs = (0..<5).map { _ in circuit.input() }
    var pool = inputs
    for _ in 0..<20 {
      let a = pool.randomElement(using: &rng) ?? .true
      let b = pool.randomElement(using: &rng) ?? .true
      let c = pool.randomElement(using: &rng) ?? .true
      let pick = Int.random(in: 0..<3, using: &rng)
      let made =
        pick == 0
        ? circuit.and(a, !b) : pick == 1 ? circuit.or(!a, c) : circuit.ite(a, b, !c)
      pool.append(made)
    }
    let root = pool.suffix(4).reduce(Bit.true) { circuit.and($0, $1) }
    let problem = Problem(circuit)
    problem.require(root)
    let verdict = problem.solve()
    var exists = false
    for bits in 0..<32 {
      let probe = Problem(circuit)
      for (i, x) in inputs.enumerated() { probe.require((bits >> i) & 1 == 1 ? x : !x) }
      probe.require(root)
      if probe.solve() == .satisfiable { exists = true }
    }
    #expect(verdict == (exists ? .satisfiable : .unsatisfiable))
    if verdict == .satisfiable { #expect(problem.value(root)) }
  }

  @Test func sharedNodesAreBuiltOnce() {
    let circuit = Circuit()
    let a = circuit.input()
    let b = circuit.input()
    #expect(circuit.and(a, b) == circuit.and(b, a))
    #expect(circuit.and(a, !a) == .false)
    #expect(circuit.or(a, !a) == .true)
    #expect(circuit.ite(a, b, b) == b)
  }
}
