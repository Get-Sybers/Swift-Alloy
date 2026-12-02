/// A conflict-driven clause-learning SAT solver.
///
/// A literal is `variable << 1 | sign`, where a sign of 1 negates. Clauses are added at decision level 0, between calls
/// to `solve`, so a solver can be reused with more clauses and different assumptions.
package struct Solver: Sendable {
  static let unassigned: UInt8 = 2
  static let noClause: Int32 = -1

  var assigns: [UInt8] = []
  var level: [Int32] = []
  var reason: [Int32] = []
  var savedPhase: [UInt8] = []
  var activity: [Double] = []
  var seen: [UInt8] = []
  var heap: [Int32] = []
  var heapIndex: [Int32] = []
  var trail: [Int32] = []
  var trailLimits: [Int32] = []
  var propagationHead = 0

  var literals: [Int32] = []
  var clauseStart: [Int32] = []
  var clauseSize: [Int32] = []
  var clauseLearnt: [Bool] = []
  var clauseDeleted: [Bool] = []
  var clauseGlue: [Int32] = []
  var clauseActivity: [Float] = []
  var learnts: [Int32] = []
  var deletedLiterals = 0
  var watches: [[Watcher]] = []

  var consistent = true
  var variableIncrement = 1.0
  var clauseIncrement: Float = 1
  var nextReduction = 2000
  var reductions = 0
  var levelStamp: [Int32] = []
  var stamp: Int32 = 0
  var toClear: [Int32] = []
  var model: [UInt8] = []

  package internal(set) var conflicts = 0
  package internal(set) var decisions = 0
  package internal(set) var propagations = 0

  package init() {}

  package var variableCount: Int { assigns.count }
  package var clauseCount: Int { clauseStart.count - learnts.count }

  package mutating func newVariable() -> Int32 {
    let v = Int32(assigns.count)
    assigns.append(Solver.unassigned)
    level.append(0)
    reason.append(Solver.noClause)
    savedPhase.append(1)
    activity.append(0)
    seen.append(0)
    heapIndex.append(-1)
    watches.append([])
    watches.append([])
    heapInsert(v)
    return v
  }

  /// Adds a clause at decision level 0. Returns false once the clauses are known to be unsatisfiable.
  @discardableResult
  package mutating func addClause(_ clause: [Int32]) -> Bool {
    guard consistent else { return false }
    var sorted = clause.sorted()
    var kept: [Int32] = []
    kept.reserveCapacity(sorted.count)
    var previous: Int32 = -1
    for l in sorted {
      let v = value(l)
      if v == 1 || l == previous ^ 1 { return true }
      if v != 0 && l != previous {
        kept.append(l)
        previous = l
      }
    }
    sorted = kept
    switch sorted.count {
    case 0:
      consistent = false
    case 1:
      enqueue(sorted[0], because: Solver.noClause)
      consistent = propagate() == Solver.noClause
    default:
      attach(storeClause(sorted, learnt: false, glue: 0))
    }
    return consistent
  }

  /// The value of a literal in the last model, or nil when the last call to `solve` found none.
  package func modelValue(_ lit: Int32) -> Bool? {
    let v = Int(lit >> 1)
    guard v < model.count else { return model.isEmpty ? nil : (lit & 1) == 1 }
    let a = model[v]
    if a == Solver.unassigned { return (lit & 1) == 1 }
    return (a ^ UInt8(lit & 1)) == 1
  }

  @inline(__always)
  func value(_ lit: Int32) -> UInt8 {
    let a = assigns[Int(lit >> 1)]
    return a == Solver.unassigned ? a : a ^ UInt8(lit & 1)
  }

  var decisionLevel: Int { trailLimits.count }

  mutating func enqueue(_ lit: Int32, because clause: Int32) {
    let v = Int(lit >> 1)
    assigns[v] = UInt8(1 ^ (lit & 1))
    level[v] = Int32(decisionLevel)
    reason[v] = clause
    trail.append(lit)
  }

  mutating func backtrack(to target: Int) {
    guard decisionLevel > target else { return }
    let bottom = Int(trailLimits[target])
    var i = trail.count - 1
    while i >= bottom {
      let lit = trail[i]
      let v = Int(lit >> 1)
      assigns[v] = Solver.unassigned
      reason[v] = Solver.noClause
      savedPhase[v] = UInt8(lit & 1)
      if heapIndex[v] < 0 { heapInsert(Int32(v)) }
      i -= 1
    }
    trail.removeSubrange(bottom...)
    trailLimits.removeSubrange(target...)
    propagationHead = bottom
  }
}
