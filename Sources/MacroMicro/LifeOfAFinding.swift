import Circuits
import SATSolver

/// P28: the life of one engine finding over T steps. Events: 0 nothing, 1 adopt, 2 withdraw, 3 the analytic passes its
/// controls, 4 the analytic fails them.
enum LifeOfAFinding {
  static let properties = [
    "W1 a withdrawn finding counts again",
    "W2 a finding from a failing analytic counts",
    "W3 adopted more than once",
    "W4 an adopted finding still counts as the engine's",
    "O1 skipped while failing, unrevoked, counts again after the analytic recovers",
    "O2 adopted after it was withdrawn",
  ]

  /// Each property's verdict, time and, when satisfiable, an example trace of events.
  static func check(steps: Int, adoptGuard: Bool, deadline: ContinuousClock.Instant?) -> [LifeResult] {
    properties.map { name in
      let cx = Circuit()
      let ev = (0..<steps).map { _ in cx.integer(0, 4) }
      let rev = (0...steps).map { _ in cx.input() }
      let ado = (0...steps).map { _ in cx.input() }
      let usb = (0...steps).map { _ in cx.input() }
      var base = [!rev[0], !ado[0]]
      for t in 0..<steps {
        if adoptGuard { base.append(cx.implies(ev[t].bit(1), !ado[t])) }
        base.append(cx.iff(rev[t + 1], cx.or(rev[t], ev[t].bit(2))))
        base.append(cx.iff(ado[t + 1], cx.or(ado[t], ev[t].bit(1))))
        base.append(cx.iff(usb[t + 1], cx.ite(ev[t].bit(3), .true, cx.ite(ev[t].bit(4), .false, usb[t]))))
      }
      let counts = (0...steps).map { cx.and([!rev[$0], !ado[$0], usb[$0]]) }
      let property: Bit
      switch name.prefix(2) {
      case "W1":
        property = cx.or((0...steps).flatMap { t in (t...steps).map { cx.and(rev[t], counts[$0]) } })
      case "W2":
        property = cx.or((0...steps).map { cx.and(!usb[$0], counts[$0]) })
      case "W3":
        let adopts = ev.map { cx.ite($0.bit(1), cx.constant(1), cx.constant(0)) }
        property = cx.atLeast(adopts.reduce(cx.constant(0)) { cx.add($0, $1) }, 2)
      case "W4":
        property = cx.or((0...steps).map { cx.and(ado[$0], counts[$0]) })
      case "O1":
        property = cx.or(
          (0...steps).flatMap { t in
            ((t + 1)..<(steps + 1)).map { cx.and([!usb[t], !rev[t], !ado[t], counts[$0]]) }
          })
      default:
        property = cx.or((0..<steps).map { cx.and(rev[$0], ev[$0].bit(1)) })
      }
      let problem = Problem(cx)
      for b in base { problem.require(b) }
      problem.require(property)
      let clock = ContinuousClock()
      let start = clock.now
      let verdict = problem.solve(until: deadline)
      let trace = verdict == .satisfiable ? ev.map { problem.value($0) } : nil
      return LifeResult(
        steps: steps, guarded: adoptGuard, property: name, result: verdict.z3Name, time: (clock.now - start).seconds,
        trace: trace)
    }
  }
}
