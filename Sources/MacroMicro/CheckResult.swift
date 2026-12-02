/// The result of one check at one scope, as the Z3 version's results.json records it.
package struct CheckResult: Codable, Sendable {
  package var name: String?
  package var principle: String?
  package var kind: String?
  package var change: String?
  package var scope: Int
  /// sat, unsat, unknown (the time limit was reached) or skipped (the run's time limit was reached first).
  package var result: String
  package var time: Double
  package var dump: String?
}
