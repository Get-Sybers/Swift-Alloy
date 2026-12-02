/// The integer codes of the encoding, the same as in z3/macro_micro_check.py.
enum Code {
  static let writer = 0
  static let engine = 1

  static let sourceWriter = 0
  static let sourceParatext = 1
  static let sourceText = 2
  static let sourceInferred = 3

  static let active = 0
  static let contested = 1
  static let feigned = 2
  static let former = 3
  static let defected = 4

  static let owned = 0
  static let projected = 1

  static let routeNone = -1
  static let routeBirth = 0
  static let routeUpbringing = 1
  static let routeOath = 2
  static let routePlace = 3
  static let routeLabel = 4

  static let kindValue = 0
  static let kindExpression = 1
  static let kindDisagreement = 2

  static let makesMember = 0
  static let makesDenies = 1
  static let makesResides = 2
  static let makesTakes = 3
  static let makesTrait = 4
  static let makesName = 5

  /// The number of distinct statements (values).
  static let statements = 3

  static let stepOverride = 0
  static let stepDefault = 5
  static let stepNone = 6
  static let step = ["override": 0, "membership": 1, "descent": 2, "birthplace": 3, "residence": 4, "default": 5, "none": 6]

  static let outNegated = 0
  static let outValue = 1
  static let outConflict = 2
  static let outNotInheritable = 3
  static let outUnknown = 4
}
