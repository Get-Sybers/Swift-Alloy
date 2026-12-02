import Circuits

/// The term helpers of the Z3 version (SEL, M2, OR, AND, If, Implies), over the model's circuit.
extension Model {
  func and(_ xs: [Bit]) -> Bit { cx.and(xs) }
  func or(_ xs: [Bit]) -> Bit { cx.or(xs) }
  func not(_ x: Bit) -> Bit { !x }
  func implies(_ a: Bit, _ b: Bit) -> Bit { cx.implies(a, b) }
  func ite(_ c: Bit, _ a: Bit, _ b: Bit) -> Bit { cx.ite(c, a, b) }
  func ite(_ c: Bit, _ a: IntTerm, _ b: IntTerm) -> IntTerm { cx.ite(c, a, b) }
  func ite(_ c: Bit, _ a: Int, _ b: Int) -> IntTerm { cx.ite(c, const(a), const(b)) }
  func ite(_ c: Bit, _ a: Int, _ b: IntTerm) -> IntTerm { cx.ite(c, const(a), b) }
  func const(_ v: Int) -> IntTerm { cx.constant(v) }
  func bit(_ b: Bool) -> Bit { b ? .true : .false }

  func eq(_ a: IntTerm, _ v: Int) -> Bit { a.bit(v) }
  func ne(_ a: IntTerm, _ v: Int) -> Bit { !a.bit(v) }
  func eq(_ a: IntTerm, _ b: IntTerm) -> Bit { cx.eq(a, b) }
  func ne(_ a: IntTerm, _ b: IntTerm) -> Bit { !cx.eq(a, b) }
  func ge(_ a: IntTerm, _ v: Int) -> Bit { cx.atLeast(a, v) }
  func gt(_ a: IntTerm, _ v: Int) -> Bit { cx.atLeast(a, v + 1) }
  func le(_ a: IntTerm, _ v: Int) -> Bit { cx.atMost(a, v) }
  func lt(_ a: IntTerm, _ v: Int) -> Bit { cx.atMost(a, v - 1) }
  func lt(_ a: IntTerm, _ b: IntTerm) -> Bit { cx.lt(a, b) }
  func le(_ a: IntTerm, _ b: IntTerm) -> Bit { cx.le(a, b) }
  func gt(_ a: IntTerm, _ b: IntTerm) -> Bit { cx.gt(a, b) }
  func ge(_ a: IntTerm, _ b: IntTerm) -> Bit { cx.ge(a, b) }

  /// vals[idx], with `fallback` when idx is outside the list.
  func sel(_ idx: IntTerm, _ vals: [Bit], _ fallback: Bool) -> Bit { cx.select(idx, vals, bit(fallback)) }
  func sel(_ idx: IntTerm, _ vals: [Bit], _ fallback: Bit) -> Bit { cx.select(idx, vals, fallback) }
  func sel(_ idx: IntTerm, _ vals: [IntTerm], _ fallback: Int) -> IntTerm { cx.select(idx, vals, const(fallback)) }
  func sel(_ idx: Int, _ vals: [Bit], _ fallback: Bool) -> Bit {
    idx >= 0 && idx < vals.count ? vals[idx] : bit(fallback)
  }
  func sel(_ idx: Int, _ vals: [IntTerm], _ fallback: Int) -> IntTerm {
    idx >= 0 && idx < vals.count ? vals[idx] : const(fallback)
  }

  /// mat[a][b], with `fallback` outside the matrix.
  func m2(_ mat: [[Bit]], _ a: IntTerm, _ b: IntTerm, _ fallback: Bool = false) -> Bit {
    sel(a, mat.map { sel(b, $0, fallback) }, fallback)
  }
  func m2(_ mat: [[Bit]], _ a: Int, _ b: IntTerm, _ fallback: Bool = false) -> Bit {
    a >= 0 && a < mat.count ? sel(b, mat[a], fallback) : bit(fallback)
  }
  func m2(_ mat: [[Bit]], _ a: IntTerm, _ b: Int, _ fallback: Bool = false) -> Bit {
    sel(a, mat.map { sel(b, $0, fallback) }, fallback)
  }

  /// The value of the first pair whose condition holds.
  func selFirst(_ pairs: [(Bit, IntTerm)], _ fallback: Int) -> IntTerm {
    var r = const(fallback)
    for (cond, v) in pairs.reversed() { r = ite(cond, v, r) }
    return r
  }

  func lt3(_ a: [IntTerm], _ b: [IntTerm]) -> Bit {
    or([lt(a[0], b[0]), and([eq(a[0], b[0]), or([lt(a[1], b[1]), and([eq(a[1], b[1]), lt(a[2], b[2])])])])])
  }

  /// C[y][x]: x is y or an ancestor of y, following `par` (a term per node, -1 for none).
  func chainMatrix(_ par: [IntTerm], _ levels: Int) -> [[Bit]] {
    let count = par.count
    var c = (0..<count).map { y in (0..<count).map { x in bit(y == x) } }
    for _ in 0..<levels {
      let previous = c
      c = (0..<count).map { y in
        (0..<count).map { x in or([bit(y == x), sel(par[y], (0..<count).map { previous[$0][x] }, false)]) }
      }
    }
    return c
  }
}
