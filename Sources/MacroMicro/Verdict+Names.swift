import SATSolver

extension Verdict {
  /// The solver's answer as the Z3 version writes it.
  var z3Name: String {
    switch self {
    case .satisfiable: "sat"
    case .unsatisfiable: "unsat"
    case .unknown: "unknown"
    }
  }
}
