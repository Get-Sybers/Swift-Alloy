/// Every result of a run, in the layout of the Z3 version's results.json.
package struct RunResults: Codable, Sendable {
  package var assertions: [CheckResult] = []
  package var finds: [CheckResult] = []
  package var mutants: [CheckResult] = []
  package var p30: [CheckResult] = []
  package var life: [LifeResult] = []
  package var consistency: [CheckResult] = []

  package init() {}
}
