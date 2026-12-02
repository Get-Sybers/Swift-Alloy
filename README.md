# Swift-Alloy

The rules of the macro-micro model, version 0.3.0 of its principles, checked in three versions under the same names:

- **Swift** (`Sources/`): the checker. It runs on macOS with Foundation and its own SAT solver, and needs nothing else.
- **Z3** (`z3/`): the same rules for the Z3 solver, in Python. It is a comparison.
- **Alloy** (`macro-micro.als`, `life-of-a-finding.als`): the same rules in Alloy 6. It is a comparison.

Each version searches every world up to a set size (its scope) for one that obeys all the rules but breaks a claim. A
result holds for that scope only; a bounded check is not a proof.

**What it is for.** A principle that contradicts another, or fails to guarantee what it claims, shows up here before
the model is ported to Swift for the app.

**What it is not.** It isn't the macro-micro model, it isn't part of the app, and it never holds a story. The rules
were translated from English into logic by an AI agent; read them against the principles below before relying on the
results.

## Files

| File | What it is |
|---|---|
| `Package.swift` | the Swift package: macOS 27, Swift 6 language mode, strict memory safety, warnings as errors |
| `Sources/SATSolver` | a conflict-driven clause-learning SAT solver, with assumptions and a deadline |
| `Sources/Circuits` | shared Boolean circuits, finite-domain integers and their encoding into clauses |
| `Sources/MacroMicro` | the rules, the resolver, the checks and finds, the broken copies of the rules, the runner |
| `Sources/mmcheck` | the command that runs the checks and writes the log and the results |
| `Tests/` | tests of each target; `Tests/MacroMicroTests/testdata/verdicts.goldens.json` holds the expected verdicts |
| `results/swift/scope-3/` | the log and results of the Swift checker at scope 3, with 120 s per check |
| `results/swift/scopes-3-to-5/` | the same at scopes 3, 4 and 5, with 600 s per check |
| `results/alloy/` | the results of the Alloy Analyzer on `life-of-a-finding.als` |
| `z3/macro_micro_check.py` | the Z3 version; `z3/run-log.txt` and `z3/results.json` are its results at scope 3 |
| `macro-micro.als` | the static rules in Alloy 6 |
| `life-of-a-finding.als` | the life of a finding (P28) in Alloy 6's changing state |
| `scripts/fetch-comparison-tools.sh` | fetches Java 21, Alloy 6.2.0 and Z3 5.4.1 into `.tools/`, pinned by SHA-256 |
| `scripts/run-alloy.sh` | runs each command of an Alloy model under a time limit per command and for the run |

## Running

The Swift checker needs Xcode 27.2 or later. Open `Package.swift` in Xcode to build and test it there, or:

```bash
swift test
```

```bash
swift run -c release mmcheck --scopes 3,4,5 --timeout 600 --total 10800 --jobs 8 --out results/swift/scopes-3-to-5
```

`--scopes` lists the scopes, `--timeout` the seconds per check, `--total` the seconds for the run, and `--jobs` how many
checks run at once. A check that reaches its time limit at one scope is not run at a larger one; checks not started
when the run's time is up are recorded as skipped. `--only` runs the checks whose name contains its text.
`UPDATE_GOLDENS=1 swift test` rewrites the goldens.

The comparisons need the tools that `scripts/fetch-comparison-tools.sh` puts in `.tools/`:

```bash
scripts/fetch-comparison-tools.sh
```

```bash
.tools/z3/venv/bin/python3 z3/macro_micro_check.py 3 120
```

```bash
scripts/run-alloy.sh life-of-a-finding.als 3 300 1800
```

## How the Swift checker works

A scope of n gives n atoms to every kind of thing, except the world (1), the makers (2) and the groups (n cultures and n
factions). Every atom has an existence flag, so a scope of n covers every smaller world too. This is the Z3 version's
encoding, ported term for term: each Z3 integer is a one-hot set of Boolean terms, each term a node of a shared circuit
in which equal nodes are built once, and the cone of each requirement is turned into clauses by Tseitin's method. The
solver learns clauses from conflicts, picks variables by activity, restarts on the Luby sequence and keeps its best
learnt clauses by glue. Independent checks run in parallel.

## Results at scope 3

| Check | Z3, scope 3 | Swift, scope 3 | Swift, largest scope finished |
|---|---|---|---|
| NoCycles | holds, 0.9 s | holds, 0.1 s | 5: holds, 1.0 s |
| NoCycles (lexicon, analytic, parentage, splinter) | holds, 1.4 s | holds, 1.1 s | 4: holds, 527.4 s |
| NoCycles (walk edges, ADDED_walk_terminates off) | counterexample, 0.9 s | counterexample, 0.1 s | 5: counterexample, 0.3 s |
| AffiliateTakesNothing | holds, 0.8 s | holds, 0.1 s | 5: holds, 1.0 s |
| AffiliateTakesNothing (global form, with splinter detours) | counterexample, 1.3 s | counterexample, 0.1 s | 5: counterexample, 1.1 s |
| SplinterCarriesOnlyListed | holds, 0.9 s | holds, 0.3 s | 5: holds, 153.0 s |
| FeignedPassesNoValue | holds, 0.8 s | holds, 0.1 s | 5: holds, 0.4 s |
| ProjectedPassesNothing | holds, 0.8 s | holds, 0.1 s | 5: holds, 0.5 s |
| GroupTraitNeverInherited | holds, 0.8 s | holds, 0.1 s | 5: holds, 0.4 s |
| NoLowerRungOverHigher | holds, 0.9 s | holds, 0.1 s | 5: holds, 0.4 s |
| NothingPreemptedByCoarser (structural hierarchy) | holds, 14.6 s | holds, 0.1 s | 5: holds, 1.9 s |
| NothingPreemptedByCoarser (parent hierarchy) | counterexample, 1.6 s | counterexample, 0.1 s | 5: counterexample, 1.0 s |
| ConflictOnlyAtEqualRank | holds, 1.2 s | holds, 1.3 s | 5: holds, 41.3 s |
| EveryPathAccounted | holds, 38.2 s | holds, 38.3 s | 3: holds, 42.5 s |
| EveryPathAccounted lemma (the rung looked at with a surviving value answers) | holds, 0.9 s | holds, 0.1 s | 5: holds, 0.4 s |
| EveryPathAccounted (unreached rungs also count) | counterexample, 1.2 s | counterexample, 0.1 s | 5: counterexample, 0.9 s |
| EngineNeverWritesWriterEntries (makers) | holds, 1.0 s | holds, 0.1 s | 5: holds, 0.4 s |
| EngineNeverWritesWriterEntries (value traces its finding) | counterexample, 0.9 s | counterexample, 0.0 s | 5: counterexample, 0.3 s |
| AdoptedOnce | holds, 3.7 s | holds, 0.1 s | 5: holds, 5.3 s |
| FailingFindingNeverCounts | holds, 0.9 s | holds, 0.0 s | 5: holds, 0.3 s |
| SourceCheckSeesEveryDifference (answer record) | counterexample, 3.0 s | counterexample, 0.2 s | 5: counterexample, 1.7 s |
| SourceCheckSeesEveryDifference (a difference has a text or inferred cause) | time limit, 121.9 s | time limit, 120.0 s | none in 300 s; holds at scope 2 |
| UnknownNeverFilled | holds, 6.5 s | holds, 1.9 s | 4: holds, 549.9 s |
| P14: an engine link to a part preempts the writer's link to the whole | instance, 1.1 s | instance, 0.1 s | 5: instance, 1.2 s |
| P27: a membership asked about on another timeline | instance, 0.9 s | instance, 0.1 s | 5: instance, 0.3 s |
| P4,P20: two candidates for one referent, each adopted into its own entry | instance, 0.9 s | instance, 0.0 s | 5: instance, 0.3 s |
| P4,P20: one entry adopts both candidates of one referent | no instance, 1.0 s | no instance, 0.0 s | 5: no instance, 0.2 s |
| P4,P20: two candidates for one referent, one waiting | instance, 0.9 s | instance, 0.0 s | 5: instance, 0.3 s |
| P7: a faction entered by a culture's routes alone | instance, 0.9 s | instance, 0.0 s | 5: instance, 0.3 s |
| P7: one entity that is both a culture and a faction | no instance, 0.8 s | no instance, 0.0 s | 5: no instance, 0.2 s |
| P30: absent member link | instance, 10.0 s | instance, 0.2 s | 5: instance, 2.6 s |
| P30: absent parent link | instance, 11.0 s | instance, 0.9 s | 5: instance, 4.3 s |
| P30: absent resides link | instance, 9.7 s | instance, 1.7 s | 5: instance, 7.0 s |

The Z3 column is `z3/run-log.txt` and the Swift column `results/swift/scope-3/`, both with 120 s per check; the Swift
runs are on an Apple M2 Max. The last column is `results/swift/scopes-3-to-5/`, with 600 s per check and 300 s for the
source-check trace. At scope 5, `NoCycles (lexicon, analytic, parentage, splinter)`, `UnknownNeverFilled` and, at
scope 4, `EveryPathAccounted` reach the time limit.

**Swift and Z3 agree on every verdict.** The broken copies of the rules agree too: each of the 14 is caught at scope 3
by both, so no check passes trivially. The life of a finding (P28) agrees over 3, 6 and 10 steps, with the adoption
guard on and off.

**Alloy and the others.** `life-of-a-finding.als` gives the same answers as the Z3 and Swift versions: a skipped
finding counts again once its analytic recovers, a finding can be adopted after it was withdrawn, and the four
assertions hold at scope 3 over up to 10 steps (`results/alloy/life-of-a-finding.tsv`). For `macro-micro.als`, the
Analyzer does not finish turning the static model into clauses: `NoCycles` is still translating after 240 s at scope 3
and after 200 s at scope 2, and `FeignedPassesNoValue` reaches 300 s at scope 3. Its static results are not compared.

## What the checks find

- **The guarantees hold** at scope 3, and the checks named in the table hold to the largest scope shown.
- **Six stricter readings fail:**
  - splinter-of links can form a cycle (P8);
  - an affiliate can take a value from above, by a detour through a splinter (P9);
  - the answer depends on which hierarchy specificity reads: the structural one, or the parent one with affiliates (P14);
  - rungs below the one that answers are never reported (P16);
  - a writer's entry can hold a `text` value that names no claim (P19, P20);
  - the source check misses differences of rung or group (P25).
- **The finds:**
  - an engine link to a sub-group preempts the writer's link to the group above it (P14);
  - one referent can become two entries that can't be merged (P4);
  - member-of, parent and resides-in links each change an answer depending on whether absence means "no" or "not
    known" (P30);
  - a finding can be adopted after it has been withdrawn (P28).

The Python reference implementation accepts a cycle of splinter-of links, and it leaves lower rungs unreported.

**One fact that the principles lack.** `ADDED_walk_terminates` keeps the inheritance walk finite. Without it, a cycle
of splinter-of links exists (the walk-edges check). It stands in for a rule that the principles and the reference
implementation do not have.

## The Alloy model

`macro-micro.als` loads and type-checks in Alloy 6.2.0. It differs from the Z3 and Swift versions in these ways:

- a rank is an `Int`; the weights 200, 100, 30, 10 and 1 are 36, 18, 6, 3 and 1, which order every rank the same way,
  so the commands use 8 bits of `Int`;
- descent looks up four generations;
- each resolver function takes a view, so the source check (P25) compares two views of one world;
- a path's first stop on the walk is chosen by `firstStop`.

Every command names the scope of every kind of thing. `for N` alone bounds all the objects together to N, and
`util/ordering` makes the scopes of `Level`, `UnitScale` and `EventScale` exact, so they are given as 7, 4 and 3.
`scripts/run-alloy.sh` writes the same commands at larger scopes.

## Reading the results

- **Holds** (no counterexample): the claim holds in every world up to that scope. That is not a proof for larger worlds.
- **Counterexample**: a world that obeys every rule and breaks the claim. The log shows it. Either the principle is
  wrong, the model lacks a rule, or the translation is wrong.
- **Instance** (for a find): the situation can happen.
- **Time limit**: the solver found neither within the time allowed.

## Terms

| Term | Meaning |
|---|---|
| entry | a culture, faction, place, character, plot-event, timeline or lexicon, made by the writer |
| finding | something the engine proposes: a link, a **claim** (a value for one property of an entry) or a **candidate** (an entry the writer hasn't made) |
| adopt | the writer takes a finding into their entries; the adopted value names the finding it came from |
| analytic | one of the engine's methods: a **signal**, which reads the text, or a **derivation**, which works from other results |
| gate | the test an analytic must pass to be used: its latest control run has enough cases, fires at or under its cap, and beats its baseline |
| source | where a value came from: `writer`; `paratext`, the matter around the story, such as a cast list or glossary; `text`; or `inferred` |
| ladder | the order in which a character's value is looked for: their own override, their memberships, descent, birthplace, residence, the world's default, then unknown; each step is a **rung** |
| view | either the full world, or the writer's own word (only the `writer` and `paratext` values) |
| scope | how many of each kind of thing a check may use in its search |

## The principles

The model encodes the principles below, as they stand in version 0.3.0. A fact or check carries the number of its
principle. The principles, their paper, their schemas and their Python reference implementation live with the
macro-micro model, not in this repository.

| | Principle | In short |
|---|---|---|
| P1 | One home | Every fact is held in one place. |
| P2 | Keys, not names or positions | Every reference is a key. An item in a list is named by its own key. |
| P3 | Typed relations | A relation has a kind, ends of known types, the properties it must and must not have, and its constraints. There is no catch-all relation. |
| P4 | One referent, one entity | Each thing in the story is one entity, and its kind is stated on it. |
| P5 | Worked-out values are not stored | Inherited traits, roll-ups and ancestry are worked out each time they are asked for. |
| P6 | A key means one thing | A trait key has one kind, one scope and one face wherever it is declared. |
| P7 | Culture and faction are different kinds | A culture is a named category of people, entered first by birth or upbringing. A faction is an organisation people join, with roles and a scale. |
| P8 | Parts form hierarchies | There are no cycles. A part is strictly finer than its parent, and a plot-event is one scale below its parent. |
| P9 | Inheritance follows structure, not association | A structural part takes from its parent. An affiliate takes nothing from above. A splinter takes only the keys it lists. |
| P10 | Places nest by scale | A mobile place, such as a ship, has no parent. |
| P11 | Belonging is one relation | A membership has a route, a standing, a hold, a strength, a role and a time. A denial is a separate fact. |
| P12 | Outward and inward | What a membership passes depends on the trait (held or shown) and on how the membership is held (owned, feigned or projected). |
| P13 | The ladder | A value is looked for rung by rung. A blocked path is set aside with its reason, and the next rung answers. |
| P14 | Specificity before rank | A value from a more specific group preempts one from a more general group in the same hierarchy. Rank decides only what specificity can't. |
| P15 | Conflicts are kept | Two values left at the same rank are both reported. Nothing is chosen at random. |
| P16 | Nothing is set aside in silence | Every path not used is reported with its reason. |
| P17 | Every value has a source | A value read from the text, or inferred, also names the analytic behind it. |
| P18 | Methods are entities | Every analytic is an object, with a key, a kind, its products, its dependencies and its controls. |
| P19 | Only an object's creator versions it | The engine never writes into the writer's entries. Its findings are its own objects. |
| P20 | Adoption names the finding | An adopted value names the finding it came from. A finding is adopted once. |
| P21 | The engine may place; only the writer describes | An engine link counts, below the writer's word, while its method passes its gate. A claim counts only once it is adopted. |
| P22 | A finding from a failing method is withdrawn | Its links, claims and candidates are revoked, and the resolver skips such a link even before it is revoked. |
| P23 | A signal is gated by negative controls | A derivation is usable when everything it depends on is usable. |
| P24 | Controls catch false findings, not missed ones | Recall is measured separately. |
| P25 | The source check | Every answer is worked out on all values and on the writer's own word, and the difference is reported. |
| P26 | Story time is the order of plot-events | A membership's `since` and `until` name plot-events. |
| P27 | Comparisons stay on one timeline | Whether a membership is in effect is judged only within one timeline. |
| P28 | Record time is the version history | When a finding was made, adopted or withdrawn is held in its versions. |
| P29 | Unknown is said, never filled | When no rung answers, the answer is "unknown". |
| P30 | The world assumption is stated | Open: whether a missing link means "no" or "not known". |
| P31 | Gap or flaw | Where the app and the model differ, either the model has a gap or the app has a flaw. |

## Keeping the versions in step

- A principle's fact or check has the same name in the Swift, Z3 and Alloy versions, and changes in all three together.
- Every check has a broken copy of its rule that it catches, in the Swift and Z3 versions.

## Sources

- [alloytools.org](https://alloytools.org/) and its [releases](https://github.com/AlloyTools/org.alloytools.alloy/releases): Alloy 6.2.0.
- [Practical Alloy: about Alloy](https://practicalalloy.github.io/chapters/about-alloy/index.html): running the jar, and Alloy 6's changing state.
- [Eclipse Temurin](https://adoptium.net/): the Java runtime the Analyzer runs on.
- [z3-solver on PyPI](https://pypi.org/project/z3-solver/): Z3 5.4.1.
- [OASIS: STIX Version 2.1](https://docs.oasis-open.org/cti/stix/v2.1/stix-v2.1.html): the object model the macro-micro model is written in.
- Eén and Sörensson, *An Extensible SAT-solver* (MiniSat), and Audemard and Simon, *Predicting Learnt Clauses Quality in Modern SAT Solvers* (Glucose): the methods of the Swift solver.
