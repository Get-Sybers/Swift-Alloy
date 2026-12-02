/// A Boolean term: a node of a circuit, possibly negated.
package struct Bit: Hashable, Sendable {
  package let raw: Int32

  package init(raw: Int32) { self.raw = raw }
  init(node: Int32, negated: Bool = false) { raw = node << 1 | (negated ? 1 : 0) }

  package static let `true` = Bit(raw: 0)
  package static let `false` = Bit(raw: 1)

  var node: Int32 { raw >> 1 }
  var negated: Bool { raw & 1 == 1 }
  var isConstant: Bool { raw >> 1 == 0 }

  package static prefix func ! (b: Bit) -> Bit { Bit(raw: b.raw ^ 1) }
}
