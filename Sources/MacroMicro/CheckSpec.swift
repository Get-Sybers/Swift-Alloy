import Circuits

/// A check of the catalogue: a violation (for an assertion) or a situation (for a find), and how to build its world.
struct CheckSpec: Sendable {
  let name: String
  let principle: String
  let builder: @Sendable (Model, Resolver) -> Bit
  var mut: Set<String> = []
  var skip: Set<String> = []
  var noFacts = false
  /// The most seconds this check may take, under the run's limit per check.
  var cap: Double?
  var lemmas: (@Sendable (Model, Resolver) -> [Bit])?
}
