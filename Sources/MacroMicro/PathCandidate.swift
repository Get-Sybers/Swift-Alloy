import Circuits

/// A path of one rung to a group, with what the resolver decides about it. A class, because deciding a rung adds to the
/// same paths that the checks then read.
final class PathCandidate {
  let kind: String
  let i: Int
  let gen: Int
  let alive: Bit
  let s: IntTerm
  let rank: IntTerm
  /// The reasons it may be set aside before the walk, in order.
  let reasons: [(String, Bit)]
  var base: Bit = .false
  var stand: Bit = .false
  var placeable: Bit = .true
  var timeok: Bit = .true

  var found: Bit = .false
  var foundx: Bit = .false
  var at = IntTerm(constant: -1)
  var val: Bit = .false
  var exc: Bit = .false
  var none: Bit = .false
  var std: Bit = .false
  var stmt = IntTerm(constant: 0)
  var pre: Bit = .false
  var surv: Bit = .false
  var top: Bit = .false
  var outranked: Bit = .false

  init(kind: String, i: Int = -1, gen: Int = 0, alive: Bit, s: IntTerm, rank: IntTerm, reasons: [(String, Bit)]) {
    self.kind = kind
    self.i = i
    self.gen = gen
    self.alive = alive
    self.s = s
    self.rank = rank
    self.reasons = reasons
  }
}
