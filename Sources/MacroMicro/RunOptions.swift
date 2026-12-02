/// What a run checks and how long it may take.
package struct RunOptions: Sendable {
  package var scopes = [3]
  /// Seconds allowed for each check.
  package var timeout = 120.0
  /// Seconds allowed for the whole run; checks not started by then are skipped.
  package var total = 4 * 3600.0
  package var jobs = 8
  /// Only the checks whose name contains this.
  package var only: String?
  package var sections: Set<String> = ["consistency", "assertions", "finds", "p30", "life", "mutants"]

  package init() {}
}
