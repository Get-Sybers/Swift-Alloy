import Testing

@testable import MacroMicro

/// Every check of the catalogue gives its golden verdict: the assertions, finds and P30 finds at scope 2, and the
/// broken copies of the rules at scope 3, where each must find a counterexample.
struct VerdictTests {
  static let far = ContinuousClock.now + .seconds(3600)

  func expect(_ section: String, _ name: String, _ verdict: String) async throws {
    if Goldens.updating {
      try await GoldenRecorder.shared.record(section, name, verdict)
      return
    }
    let goldens = try Goldens.load()
    #expect(verdict == goldens[section: section][name], "\(name)")
  }

  @Test(arguments: Catalogue.assertions.map(\.name))
  func assertion(_ name: String) async throws {
    let spec = try #require(Catalogue.assertions.first { $0.name == name })
    let outcome = Checker.run(spec, scope: 2, mut: spec.mut, skip: spec.skip, deadline: Self.far)
    try await expect("assertions", name, outcome.verdict)
  }

  @Test(arguments: Catalogue.finds.map(\.name))
  func find(_ name: String) async throws {
    let spec = try #require(Catalogue.finds.first { $0.name == name })
    let outcome = Checker.run(spec, scope: 2, mut: spec.mut, skip: spec.skip, deadline: Self.far)
    try await expect("finds", name, outcome.verdict)
  }

  @Test(arguments: Catalogue.p30Kinds.map(\.rawValue))
  func absentLink(_ kind: String) async throws {
    let link = try #require(LinkKind(rawValue: kind))
    try await expect("p30", kind, Checker.p30(link, scope: 2, deadline: Self.far).verdict)
  }

  @Test(arguments: Catalogue.mutants.keys.sorted())
  func brokenRuleIsCaught(_ name: String) async throws {
    let spec = try #require(Catalogue.assertions.first { $0.name == name })
    let change = try #require(Catalogue.mutants[name])
    let outcome = Checker.run(
      spec, scope: 3, mut: Set(change.mut), skip: Set(change.skip).union(spec.skip), deadline: Self.far)
    #expect(outcome.verdict == "sat", "\(name)")
    try await expect("mutants", name, outcome.verdict)
  }

  @Test(arguments: [3, 6, 10])
  func lifeOfAFinding(steps: Int) async throws {
    for adoptGuard in [true, false] {
      for result in LifeOfAFinding.check(steps: steps, adoptGuard: adoptGuard, deadline: Self.far) {
        try await expect("life", "steps \(steps), guard \(adoptGuard): \(result.property)", result.result)
      }
    }
  }
}
