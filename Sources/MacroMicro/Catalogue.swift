/// The checks, in the order and under the names of the Z3 version.
enum Catalogue {
  static let assertions: [CheckSpec] = [
    CheckSpec(name: "NoCycles", principle: "P8", builder: Assertions.noCycles),
    CheckSpec(
      name: "NoCycles (lexicon, analytic, parentage, splinter)", principle: "P8", builder: Assertions.noCyclesOther),
    CheckSpec(
      name: "NoCycles (walk edges, ADDED_walk_terminates off)", principle: "P8,P9",
      builder: Assertions.noCyclesCombined, skip: ["ADDED_walk_terminates"]),
    CheckSpec(name: "AffiliateTakesNothing", principle: "P9", builder: Assertions.affiliateTakesNothing),
    CheckSpec(
      name: "AffiliateTakesNothing (global form, with splinter detours)", principle: "P9",
      builder: Assertions.affiliateGlobal),
    CheckSpec(name: "SplinterCarriesOnlyListed", principle: "P9", builder: Assertions.splinterCarriesOnlyListed),
    CheckSpec(name: "FeignedPassesNoValue", principle: "P12", builder: Assertions.feignedPassesNoValue),
    CheckSpec(name: "ProjectedPassesNothing", principle: "P12", builder: Assertions.projectedPassesNothing),
    CheckSpec(name: "GroupTraitNeverInherited", principle: "P12", builder: Assertions.groupTraitNeverInherited),
    CheckSpec(name: "NoLowerRungOverHigher", principle: "P13", builder: Assertions.noLowerRungOverHigher),
    CheckSpec(
      name: "NothingPreemptedByCoarser (structural hierarchy)", principle: "P14",
      builder: Assertions.nothingPreemptedByCoarser("TR")),
    CheckSpec(
      name: "NothingPreemptedByCoarser (parent hierarchy)", principle: "P14",
      builder: Assertions.nothingPreemptedByCoarser("PR")),
    CheckSpec(name: "ConflictOnlyAtEqualRank", principle: "P15", builder: Assertions.conflictOnlyAtEqualRank),
    CheckSpec(name: "EveryPathAccounted", principle: "P16", builder: Assertions.everyPathAccounted, noFacts: true),
    CheckSpec(
      name: "EveryPathAccounted lemma (the rung looked at with a surviving value answers)", principle: "P16",
      builder: Assertions.rungAnswersWhenLookedAt),
    CheckSpec(
      name: "EveryPathAccounted (unreached rungs also count)", principle: "P16",
      builder: Assertions.everyPathAccountedStrong),
    CheckSpec(
      name: "EngineNeverWritesWriterEntries (makers)", principle: "P19",
      builder: Assertions.engineNeverWritesWriterEntriesMaker),
    CheckSpec(
      name: "EngineNeverWritesWriterEntries (value traces its finding)", principle: "P19,P20",
      builder: Assertions.engineNeverWritesWriterEntriesTrace),
    CheckSpec(name: "AdoptedOnce", principle: "P20", builder: Assertions.adoptedOnce),
    CheckSpec(name: "FailingFindingNeverCounts", principle: "P22", builder: Assertions.failingFindingNeverCounts),
    CheckSpec(
      name: "SourceCheckSeesEveryDifference (answer record)", principle: "P25", builder: Assertions.sourceCheck),
    CheckSpec(
      name: "SourceCheckSeesEveryDifference (a difference has a text or inferred cause)", principle: "P25",
      builder: Assertions.sourceCheckTrace, cap: 300),
    CheckSpec(
      name: "UnknownNeverFilled", principle: "P29", builder: Assertions.unknownNeverFilled,
      lemmas: Assertions.walkLemmas),
  ]

  /// For an assertion, the change that should break it: a mutation of the resolver, or facts left out.
  static let mutants: [String: (mut: [String], skip: [String])] = [
    "NoCycles": ([], ["P8_*", "ADDED_walk_terminates"]),
    "AffiliateTakesNothing": (["aff_blind"], []),
    "SplinterCarriesOnlyListed": (["spl_all"], []),
    "FeignedPassesNoValue": (["feigned_passes"], []),
    "ProjectedPassesNothing": (["projected_passes"], []),
    "GroupTraitNeverInherited": (["group_passes", "no_group_shortcut"], []),
    "NoLowerRungOverHigher": (["rung_swap"], []),
    "NothingPreemptedByCoarser (structural hierarchy)": (["no_preempt"], []),
    "ConflictOnlyAtEqualRank": (["conflict_any"], []),
    "EveryPathAccounted": (["drop_pre"], []),
    "EngineNeverWritesWriterEntries (makers)": ([], ["P19_entries_by_writer", "P19_findings_by_engine"]),
    "AdoptedOnce": ([], ["P20_claim_adopted_once", "P20_candidate_adopted_once", "P20_link_adopted_once"]),
    "FailingFindingNeverCounts": (["gate_off"], []),
    "UnknownNeverFilled": (["fill"], []),
  ]

  static let finds: [CheckSpec] = [
    CheckSpec(
      name: "P14: an engine link to a part preempts the writer's link to the whole", principle: "P14",
      builder: Finds.enginePartPreemptsWriterWhole),
    CheckSpec(
      name: "P27: a membership asked about on another timeline", principle: "P27", builder: Finds.otherTimeline),
    CheckSpec(
      name: "P4,P20: two candidates for one referent, each adopted into its own entry", principle: "P4,P20",
      builder: Finds.twoCandidatesOneReferent),
    CheckSpec(
      name: "P4,P20: one entry adopts both candidates of one referent", principle: "P4,P20",
      builder: Finds.oneEntryAdoptsBoth),
    CheckSpec(
      name: "P4,P20: two candidates for one referent, one waiting", principle: "P4,P20", builder: Finds.waitingPair),
    CheckSpec(name: "P7: a faction entered by a culture's routes alone", principle: "P7", builder: Finds.familyFaction),
    CheckSpec(
      name: "P7: one entity that is both a culture and a faction", principle: "P7", builder: Finds.bothInOneEntity),
  ]

  static let p30Kinds: [LinkKind] = [.member, .parent, .resides]

  /// A mutant's change, written as the Z3 version prints it.
  static func describe(_ change: (mut: [String], skip: [String])) -> String {
    let (key, items) = change.mut.isEmpty ? ("skip", change.skip) : ("mut", change.mut)
    let inner = items.map { "'\($0)'" }.joined(separator: ", ") + (items.count == 1 ? "," : "")
    return "{'\(key)': (\(inner))}"
  }
}
