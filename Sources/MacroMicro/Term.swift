import Circuits

/// A part of an answer record: a Boolean or an integer term.
enum Term {
  case bit(Bit)
  case integer(IntTerm)
}
