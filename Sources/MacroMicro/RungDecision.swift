import Circuits

/// What a rung gives: its paths, whether any survives, and whether the top ones disagree.
struct RungDecision {
  let cands: [PathCandidate]
  let any: Bit
  let conflict: Bit
}
