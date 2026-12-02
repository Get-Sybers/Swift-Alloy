/// A shared Boolean circuit of n-ary conjunctions and if-then-else nodes over free inputs. Equal nodes are built once,
/// and constants are folded as nodes are made.
package final class Circuit {
  enum Kind: UInt8 {
    case constant
    case input
    case and
    case ite
  }

  var kinds: [Kind] = [.constant]
  var firstOperand: [Int32] = [0]
  var operandCount: [Int32] = [0]
  var operands: [Int32] = []
  var conjunctions: [[Int32]: Int32] = [:]
  var choices: [SIMD3<Int32>: Int32] = [:]
  /// The one-hot groups of the integer variables: exactly one input of each holds.
  package private(set) var exactlyOne: [[Bit]] = []

  package init() {}

  package var nodeCount: Int { kinds.count }

  package func input() -> Bit {
    kinds.append(.input)
    firstOperand.append(Int32(operands.count))
    operandCount.append(0)
    return Bit(node: Int32(kinds.count - 1))
  }

  package func and(_ xs: [Bit]) -> Bit {
    var raws: [Int32] = []
    raws.reserveCapacity(xs.count)
    for x in xs {
      if x == .false { return .false }
      if x != .true { raws.append(x.raw) }
    }
    raws.sort()
    var kept: [Int32] = []
    kept.reserveCapacity(raws.count)
    for r in raws {
      if let last = kept.last {
        if r == last { continue }
        if r == last ^ 1 { return .false }
      }
      kept.append(r)
    }
    if kept.isEmpty { return .true }
    if kept.count == 1 { return Bit(raw: kept[0]) }
    if let n = conjunctions[kept] { return Bit(node: n) }
    let n = node(.and, kept)
    conjunctions[kept] = n
    return Bit(node: n)
  }

  package func and(_ a: Bit, _ b: Bit) -> Bit { and([a, b]) }
  package func or(_ xs: [Bit]) -> Bit { !and(xs.map { !$0 }) }
  package func or(_ a: Bit, _ b: Bit) -> Bit { !and([!a, !b]) }
  package func implies(_ a: Bit, _ b: Bit) -> Bit { or(!a, b) }
  package func iff(_ a: Bit, _ b: Bit) -> Bit { ite(a, b, !b) }
  package func xor(_ a: Bit, _ b: Bit) -> Bit { ite(a, !b, b) }

  package func ite(_ c: Bit, _ t: Bit, _ e: Bit) -> Bit {
    if c == .true { return t }
    if c == .false { return e }
    if t == e { return t }
    if c.negated { return ite(!c, e, t) }
    if t == .true || t == c { return or(c, e) }
    if t == .false || t == !c { return and(!c, e) }
    if e == .true || e == !c { return or(!c, t) }
    if e == .false || e == c { return and(c, t) }
    if t.negated { return !ite(c, !t, !e) }
    let key = SIMD3(c.raw, t.raw, e.raw)
    if let n = choices[key] { return Bit(node: n) }
    let n = node(.ite, [c.raw, t.raw, e.raw])
    choices[key] = n
    return Bit(node: n)
  }

  private func node(_ kind: Kind, _ ops: [Int32]) -> Int32 {
    kinds.append(kind)
    firstOperand.append(Int32(operands.count))
    operandCount.append(Int32(ops.count))
    operands.append(contentsOf: ops)
    return Int32(kinds.count - 1)
  }

  func addExactlyOne(_ group: [Bit]) { exactlyOne.append(group) }
}
