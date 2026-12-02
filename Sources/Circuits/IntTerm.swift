/// An integer term over a finite set of values: for each value, the Boolean term that holds when the term takes it.
/// Exactly one of them holds in any model of the circuit's domain constraints.
package struct IntTerm: Sendable {
  /// The values the term may take, ascending.
  package let values: [Int]
  package let bits: [Bit]

  /// Keeps only the values whose term is not constantly false.
  package init(values: [Int], bits: [Bit]) {
    var vs: [Int] = []
    var bs: [Bit] = []
    for (v, b) in zip(values, bits) where b != .false {
      vs.append(v)
      bs.append(b)
    }
    self.values = vs
    self.bits = bs
  }

  package init(constant v: Int) {
    values = [v]
    bits = [.true]
  }

  /// The term that holds when the value is `v`.
  package func bit(_ v: Int) -> Bit {
    var lo = 0
    var hi = values.count - 1
    while lo <= hi {
      let mid = (lo + hi) >> 1
      if values[mid] == v { return bits[mid] }
      if values[mid] < v { lo = mid + 1 } else { hi = mid - 1 }
    }
    return .false
  }

  package var constantValue: Int? { bits.count == 1 && bits[0] == .true ? values[0] : nil }

  /// The term plus a constant.
  package func shifted(by k: Int) -> IntTerm { IntTerm(values: values.map { $0 + k }, bits: bits) }
}
