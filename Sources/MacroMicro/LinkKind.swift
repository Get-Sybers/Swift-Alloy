/// The kinds of link, each with n links in a scope of n.
enum LinkKind: String, CaseIterable, Sendable {
  case member
  case denies
  case resides
  case takes
  case parent
  case splinter

  /// The product an analytic must have to make a link of this kind.
  var product: Int? {
    switch self {
    case .member: Code.makesMember
    case .denies: Code.makesDenies
    case .resides: Code.makesResides
    case .takes: Code.makesTakes
    case .parent, .splinter: nil
    }
  }

  var shortName: String {
    switch self {
    case .member: "M"
    case .denies: "DN"
    case .resides: "RS"
    case .takes: "TP"
    case .parent: "PO"
    case .splinter: "SP"
    }
  }
}
