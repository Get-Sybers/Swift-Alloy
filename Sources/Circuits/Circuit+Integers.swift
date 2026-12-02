extension Circuit {
  /// A free integer that takes exactly one value from `low` to `high`.
  package func integer(_ low: Int, _ high: Int) -> IntTerm {
    let values = Array(low...high)
    if values.count == 1 { return IntTerm(constant: low) }
    let bits = values.map { _ in input() }
    addExactlyOne(bits)
    return IntTerm(values: values, bits: bits)
  }

  package func constant(_ v: Int) -> IntTerm { IntTerm(constant: v) }

  package func eq(_ a: IntTerm, _ b: IntTerm) -> Bit {
    var i = 0
    var j = 0
    var terms: [Bit] = []
    while i < a.values.count && j < b.values.count {
      if a.values[i] == b.values[j] {
        terms.append(and(a.bits[i], b.bits[j]))
        i += 1
        j += 1
      } else if a.values[i] < b.values[j] {
        i += 1
      } else {
        j += 1
      }
    }
    return or(terms)
  }

  package func eq(_ a: IntTerm, _ v: Int) -> Bit { a.bit(v) }

  /// a < b, or a <= b when `orEqual`.
  package func less(_ a: IntTerm, _ b: IntTerm, orEqual: Bool = false) -> Bit {
    var above = [Bit](repeating: .false, count: b.values.count + 1)
    var k = b.values.count - 1
    while k >= 0 {
      above[k] = or(b.bits[k], above[k + 1])
      k -= 1
    }
    var terms: [Bit] = []
    var j = 0
    for (i, v) in a.values.enumerated() {
      while j < b.values.count && (orEqual ? b.values[j] < v : b.values[j] <= v) { j += 1 }
      terms.append(and(a.bits[i], above[j]))
    }
    return or(terms)
  }

  /// The term is at least `v`.
  package func atLeast(_ a: IntTerm, _ v: Int) -> Bit { or(zip(a.values, a.bits).filter { $0.0 >= v }.map(\.1)) }
  /// The term is at most `v`.
  package func atMost(_ a: IntTerm, _ v: Int) -> Bit { or(zip(a.values, a.bits).filter { $0.0 <= v }.map(\.1)) }

  package func lt(_ a: IntTerm, _ b: IntTerm) -> Bit { less(a, b) }
  package func le(_ a: IntTerm, _ b: IntTerm) -> Bit { less(a, b, orEqual: true) }
  package func gt(_ a: IntTerm, _ b: IntTerm) -> Bit { less(b, a) }
  package func ge(_ a: IntTerm, _ b: IntTerm) -> Bit { less(b, a, orEqual: true) }

  package func ite(_ c: Bit, _ a: IntTerm, _ b: IntTerm) -> IntTerm {
    if c == .true { return a }
    if c == .false { return b }
    let values = Array(Set(a.values).union(b.values)).sorted()
    return IntTerm(values: values, bits: values.map { ite(c, a.bit($0), b.bit($0)) })
  }

  package func add(_ a: IntTerm, _ b: IntTerm) -> IntTerm {
    var sums: [Int: [Bit]] = [:]
    for (i, x) in a.values.enumerated() {
      for (j, y) in b.values.enumerated() { sums[x + y, default: []].append(and(a.bits[i], b.bits[j])) }
    }
    let values = sums.keys.sorted()
    return IntTerm(values: values, bits: values.map { or(sums[$0] ?? []) })
  }

  package func scale(_ a: IntTerm, _ k: Int) -> IntTerm {
    if k == 0 { return constant(0) }
    let pairs = zip(a.values.map { $0 * k }, a.bits).sorted { $0.0 < $1.0 }
    return IntTerm(values: pairs.map(\.0), bits: pairs.map(\.1))
  }

  package func negate(_ a: IntTerm) -> IntTerm { scale(a, -1) }
  package func subtract(_ a: IntTerm, _ b: IntTerm) -> IntTerm { add(a, negate(b)) }

  /// vals[idx], or `fallback` when idx is outside the list.
  package func select(_ idx: IntTerm, _ vals: [Bit], _ fallback: Bit) -> Bit {
    var terms: [Bit] = []
    var outside: [Bit] = []
    for (v, b) in zip(idx.values, idx.bits) {
      if v >= 0 && v < vals.count { terms.append(and(b, vals[v])) } else { outside.append(b) }
    }
    if fallback != .false && !outside.isEmpty { terms.append(and(or(outside), fallback)) }
    return or(terms)
  }

  package func select(_ idx: IntTerm, _ vals: [IntTerm], _ fallback: IntTerm) -> IntTerm {
    var cases: [Int: [Bit]] = [:]
    var outside: [Bit] = []
    for (v, b) in zip(idx.values, idx.bits) {
      if v >= 0 && v < vals.count {
        for (u, ub) in zip(vals[v].values, vals[v].bits) { cases[u, default: []].append(and(b, ub)) }
      } else {
        outside.append(b)
      }
    }
    if !outside.isEmpty {
      let away = or(outside)
      for (u, ub) in zip(fallback.values, fallback.bits) { cases[u, default: []].append(and(away, ub)) }
    }
    let values = cases.keys.sorted()
    return IntTerm(values: values, bits: values.map { or(cases[$0] ?? []) })
  }
}
