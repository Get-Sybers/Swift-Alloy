/// Runs the catalogue: every check at each scope (stopping at the first scope that times out), several checks at a
/// time, each under its own time limit and all under the run's.
package enum Runner {
  enum Section: Sendable {
    case consistency
    case assertion(Int)
    case find(Int)
    case p30(LinkKind)
    case mutant(Int)
    case life
  }

  struct Entry: Sendable {
    let order: Int
    let section: Section
    let results: [CheckResult]
    let life: [LifeResult]
    let lines: [String]
  }

  /// Runs the checks; `report` gets each finished job's log lines as they come.
  package static func run(_ options: RunOptions, report: @escaping @Sendable (String) -> Void) async -> (
    RunResults, [String]
  ) {
    let clock = ContinuousClock()
    let end = clock.now + .seconds(options.total)
    var jobs: [(Int, Section)] = []
    let wanted = { (name: String) in options.only.map { name.contains($0) } ?? true }
    if options.sections.contains("consistency") && options.only == nil { jobs.append((jobs.count, .consistency)) }
    if options.sections.contains("assertions") {
      for (i, spec) in Catalogue.assertions.enumerated() where wanted(spec.name) { jobs.append((jobs.count, .assertion(i))) }
    }
    if options.sections.contains("finds") {
      for (i, spec) in Catalogue.finds.enumerated() where wanted(spec.name) { jobs.append((jobs.count, .find(i))) }
    }
    if options.sections.contains("p30") && wanted("P30") {
      for kind in Catalogue.p30Kinds { jobs.append((jobs.count, .p30(kind))) }
    }
    if options.sections.contains("life") && wanted("P28") { jobs.append((jobs.count, .life)) }
    if options.sections.contains("mutants") && options.only == nil {
      for (i, spec) in Catalogue.assertions.enumerated() where Catalogue.mutants[spec.name] != nil {
        jobs.append((jobs.count, .mutant(i)))
      }
    }
    var entries: [Entry] = []
    await withTaskGroup(of: Entry.self) { group in
      var next = 0
      while next < min(options.jobs, jobs.count) {
        let job = jobs[next]
        group.addTask { perform(job.0, job.1, options, end: end) }
        next += 1
      }
      for await entry in group {
        entries.append(entry)
        report(entry.lines.joined(separator: "\n"))
        if next < jobs.count {
          let job = jobs[next]
          group.addTask { perform(job.0, job.1, options, end: end) }
          next += 1
        }
      }
    }
    entries.sort { $0.order < $1.order }
    var results = RunResults()
    for e in entries {
      switch e.section {
      case .consistency: results.consistency += e.results
      case .assertion: results.assertions += e.results
      case .find: results.finds += e.results
      case .p30: results.p30 += e.results
      case .mutant: results.mutants += e.results
      case .life: results.life += e.life
      }
    }
    return (results, entries.flatMap(\.lines))
  }

  static func perform(_ order: Int, _ section: Section, _ options: RunOptions, end: ContinuousClock.Instant) -> Entry {
    let clock = ContinuousClock()
    let deadline = { (cap: Double?) in min(clock.now + .seconds(min(options.timeout, cap ?? options.timeout)), end) }
    var results: [CheckResult] = []
    var lines: [String] = []
    var life: [LifeResult] = []
    let f1 = { (x: Double) in x.fixed(1) }
    switch section {
    case .consistency:
      for n in options.scopes {
        guard clock.now < end else { break }
        let o = Checker.consistency(scope: n, deadline: deadline(nil))
        lines.append("[consistency] scope \(n): facts and a non-empty world: \(o.verdict) in \(f1(o.solveTime))s")
        results.append(CheckResult(scope: n, result: o.verdict, time: o.solveTime))
      }
    case .assertion(let i), .find(let i):
      let isFind = if case .find = section { true } else { false }
      let spec = isFind ? Catalogue.finds[i] : Catalogue.assertions[i]
      for n in options.scopes {
        guard clock.now < end else {
          lines.append(skippedLine(spec.name, n))
          results.append(CheckResult(name: spec.name, principle: spec.principle, scope: n, result: "skipped", time: 0))
          break
        }
        let o = Checker.run(spec, scope: n, mut: spec.mut, skip: spec.skip, deadline: deadline(spec.cap))
        let word =
          isFind
          ? (o.verdict == "sat" ? "instance" : o.verdict == "unsat" ? "no instance" : o.verdict)
          : (o.verdict == "unsat" ? "no counterexample" : o.verdict == "sat" ? "COUNTEREXAMPLE" : o.verdict)
        let label = isFind ? "[find] \(spec.name) scope \(n)" : "[check] \(spec.name) (\(spec.principle)) scope \(n)"
        lines.append("\(label): \(word) (build \(f1(o.buildTime))s, solve \(f1(o.solveTime))s)")
        if let dump = o.dump { lines.append(dump) }
        results.append(
          CheckResult(
            name: spec.name, principle: spec.principle, scope: n, result: o.verdict, time: o.buildTime + o.solveTime,
            dump: o.dump))
        if o.verdict == "unknown" { break }
      }
    case .p30(let kind):
      for n in options.scopes {
        guard clock.now < end else { break }
        let o = Checker.p30(kind, scope: n, deadline: deadline(nil))
        let word = o.verdict == "sat" ? "instance" : o.verdict == "unsat" ? "no instance" : "timeout"
        lines.append(
          "[find] P30: an answer that changes when an absent \(kind.rawValue) link is read as 'not known' scope \(n): "
            + "\(word) (build \(f1(o.buildTime))s, solve \(f1(o.solveTime))s)")
        if let dump = o.dump { lines.append(dump) }
        results.append(
          CheckResult(kind: kind.rawValue, scope: n, result: o.verdict, time: o.buildTime + o.solveTime, dump: o.dump))
        if o.verdict == "unknown" { break }
      }
    case .life:
      for adoptGuard in [true, false] {
        for steps in [3, 6, 10] {
          for x in LifeOfAFinding.check(steps: steps, adoptGuard: adoptGuard, deadline: deadline(60)) {
            let trace = x.trace.map { " trace [" + $0.map(String.init).joined(separator: ", ") + "]" } ?? ""
            lines.append(
              "[life] P28 steps \(steps), adopt guard \(adoptGuard ? "on" : "off"): \(x.property): \(x.result) "
                + "(\(x.time.fixed(2))s)\(trace)")
            life.append(x)
          }
        }
      }
    case .mutant(let i):
      let spec = Catalogue.assertions[i]
      let change = Catalogue.mutants[spec.name] ?? ([], [])
      let n = 3
      let o = Checker.run(
        spec, scope: n, mut: Set(change.mut), skip: Set(change.skip).union(spec.skip), deadline: deadline(300))
      let word = o.verdict == "sat" ? "counterexample found (the check can fail)" : o.verdict
      lines.append(
        "[mutant] \(spec.name) with \(Catalogue.describe(change)): scope \(n): \(word) (\(f1(o.buildTime + o.solveTime))s)")
      results.append(
        CheckResult(
          name: spec.name, change: Catalogue.describe(change), scope: n, result: o.verdict,
          time: o.buildTime + o.solveTime, dump: o.dump))
    }
    return Entry(order: order, section: section, results: results, life: life, lines: lines)
  }

  static func skippedLine(_ name: String, _ n: Int) -> String {
    "[skipped] \(name) scope \(n): the run's time limit was reached first"
  }
}
