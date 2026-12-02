/// A clause watching one of its literals, with another of its literals that, when true, satisfies the clause.
struct Watcher: Sendable {
  var clause: Int32
  var blocker: Int32
}
