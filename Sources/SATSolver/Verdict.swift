/// The answer of a call to `Solver.solve`.
package enum Verdict: String, Sendable, Codable {
  case satisfiable
  case unsatisfiable
  /// The time limit was reached first.
  case unknown
}
