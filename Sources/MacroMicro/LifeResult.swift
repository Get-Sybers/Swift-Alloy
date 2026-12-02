/// The result of one property of the life of a finding.
package struct LifeResult: Codable, Sendable {
  package let steps: Int
  package let guarded: Bool
  package let property: String
  package let result: String
  package let time: Double
  package let trace: [Int]?

  enum CodingKeys: String, CodingKey {
    case steps
    case guarded = "guard"
    case property = "prop"
    case result
    case time
    case trace
  }
}
