import Foundation

/// The expected verdicts, in testdata/verdicts.goldens.json. `UPDATE_GOLDENS=1 swift test` rewrites them.
struct Goldens: Codable {
  var assertions: [String: String] = [:]
  var finds: [String: String] = [:]
  var p30: [String: String] = [:]
  var mutants: [String: String] = [:]
  var life: [String: String] = [:]

  static let url = URL(fileURLWithPath: #filePath).deletingLastPathComponent()
    .appendingPathComponent("testdata/verdicts.goldens.json")

  static var updating: Bool { ProcessInfo.processInfo.environment["UPDATE_GOLDENS"] == "1" }

  static func load() throws -> Goldens { try JSONDecoder().decode(Goldens.self, from: Data(contentsOf: url)) }

  subscript(section section: String) -> [String: String] {
    get {
      switch section {
      case "assertions": assertions
      case "finds": finds
      case "p30": p30
      case "mutants": mutants
      default: life
      }
    }
    set {
      switch section {
      case "assertions": assertions = newValue
      case "finds": finds = newValue
      case "p30": p30 = newValue
      case "mutants": mutants = newValue
      default: life = newValue
      }
    }
  }
}
