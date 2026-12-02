import Circuits

/// A free variable of a model, by name, so two models of one circuit can be made to agree on it.
enum ModelVariable {
  case bit(String, Bit)
  case integer(String, IntTerm)
}
