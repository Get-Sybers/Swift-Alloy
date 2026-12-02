import Foundation

/// Collects the verdicts of a test run while goldens are being rewritten, and writes them once at the end.
actor GoldenRecorder {
  static let shared = GoldenRecorder()
  var goldens = (try? Goldens.load()) ?? Goldens()

  func record(_ section: String, _ name: String, _ verdict: String) throws {
    goldens[section: section][name] = verdict
    let encoder = JSONEncoder()
    encoder.outputFormatting = [.prettyPrinted, .sortedKeys]
    try encoder.encode(goldens).write(to: Goldens.url)
  }
}
