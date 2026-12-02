extension Double {
  /// The number with a fixed count of decimals, as the logs write seconds.
  func fixed(_ digits: Int) -> String {
    var scale = 1
    for _ in 0..<digits { scale *= 10 }
    let v = Int((self * Double(scale)).rounded())
    let fraction = String(v % scale)
    let decimals = digits > 0 ? "." + String(repeating: "0", count: digits - fraction.count) + fraction : ""
    return String(v / scale) + decimals
  }
}
