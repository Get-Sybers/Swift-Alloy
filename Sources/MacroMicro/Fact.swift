import Circuits

/// A rule of the model, named after its principle.
struct Fact {
  let name: String
  let principle: String
  let expr: Bit
}
