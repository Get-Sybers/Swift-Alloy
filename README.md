# The Alloy model

**Goal.** The rules of the macro-micro model stated in Alloy, under the same names as in the principles and the Z3 version, and checked by the Analyzer.

**Intent.** To ensure that a principle that contradicts another, or fails to guarantee what it claims, is found before the model is ported to Swift for the app.

`macro-micro.als` restates the rules of the macro-micro model in Alloy 6, a language for describing a design exactly. The Alloy Analyzer takes such a description and searches every world up to a set size for one that obeys all the rules but breaks a claim. If it finds one, it shows it.

**What it is not.** It isn't the macro-micro model, it isn't part of the Swift port, and the app doesn't use it. It never holds a story, and nothing ships with it. It tests the principles: whether they are consistent with each other, and whether they guarantee what they claim to. When a check fails and the translation is sound, the fix goes into the principles or the model, not into this file.

**Is it AI?** No. The Analyzer turns the model into a problem in logic, and its built-in solvers search every world up to the size given. For that size the result is exact and repeatable. The rules themselves, though, were translated from English into logic by an AI agent. Read them against the principles, summarised below, before relying on the results.

## Files

| File | What it is |
|---|---|
| `macro-micro.als` | the model in Alloy 6; written, but not yet run |
| `z3/macro_micro_check.py` | the same rules, under the same names, written for the Z3 solver; run |
| `z3/run-log.txt` | the log of the Z3 run, with every result and each counterexample or example found |
| `z3/results.json` | the same results, for programs to read |

## The macro-micro model

The macro-micro model describes the world of a novel: its cultures and factions, places, characters, plot-events and timelines, and the links between them. It is written as STIX 2.1 objects. Two parties write into it:
- **the writer,** whose entries are the authority;
- **the engine,** the app's reader, which reads the manuscript and proposes findings.

The model is the reference for the world model of a writing app, and is to be ported to Swift for that app. Its principles, its paper, its schemas and its Python reference implementation live with the model, not in this repository. The principles are summarised below as they stand in version 0.3.0.

A second version of the same rules, written for the Z3 solver under the same names, is in `z3/`. That version was run on 2 December 2026. The Alloy version has not been run yet.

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
| scope | how many of each kind of thing the Analyzer may use in its search |

## The principles

The model encodes the principles below. A fact or check in the file carries the number of its principle.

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
| P30 | The world assumption is stated | Not yet settled: whether a missing link means "no" or "not known". |
| P31 | Gap or flaw | Where the app and the model differ, either the model has a gap or the app has a flaw. |

## What's in the file

The file is laid out in this order.

1. **Signatures: the kinds of thing.**
   - Makers: writer and engine.
   - Sources: writer, paratext, text and inferred.
   - Entries: world, culture, faction, place, character, timeline, plot-event and lexicon.
   - Keys, with their kind, scope and face.
   - Analytics (signals and derivations), with their runs.
   - Claims and candidates.
   - One signature for each kind of link: member-of, denies, resides-in, takes-part-in, parent-of and splinter-of. A member-of link carries its route, standing, hold, strength, `since`, `until`, maker and analytic.
   - Ordered levels, unit scales and event scales.
2. **Facts: the rules.** There are 34, most named after their principle, such as `P2_unique_keys`, `P8_culture_no_circle`, `P19_entries_by_writer` and `P20_adopt_claim`.
3. **The resolver, as functions.**
   - `passes`: what a membership passes on (P12).
   - The ladder's rungs: override, membership, descent, birthplace, residence and the world's default.
   - `rank`, `conflictIn`, `answer` and `notUsed`.
   - Each function takes a view, so that the source check (P25) can compare the two.
4. **Checks: 24 assertions and 26 `check` commands.**
   - One assertion for each guarantee the principles make, from `NoCycles` (P8) to `UnknownNeverFilled` (P29).
   - Stricter readings of some of them, with names ending in `Global`, `Parent`, `Strong` or `Trace`.
5. **Finds: 8 `run` commands,** each asking whether a situation can happen:
   - an engine link to a sub-group preempting the writer's link to the group above it (P14);
   - an answer changing when absence reads "not known" (P30);
   - two candidates for one referent (P4), and the same with one of them still waiting;
   - a membership asked about on another timeline (P27);
   - a faction entered by birth or upbringing alone, such as a family (P7);
   - two runs on the life of a finding.
6. **The life of a finding (P28).** A small model that uses Alloy 6's changing state (`var`) to follow a finding as it waits, is adopted and is withdrawn, over up to 10 steps.

**One fact that the principles lack.** `ADDED_walk_terminates` keeps the inheritance walk finite. Without it, the Z3 version found a cycle of splinter-of links, and the Python reference implementation accepts one. Until the principles and the reference implementation gain that rule, this fact stands in for it.

## What the Z3 version found

The Z3 version was run on 2 December 2026 with three of each kind of thing. Its log is `z3/run-log.txt`. Until the Analyzer has run the Alloy version, these results are the baseline to compare against.

- **The guarantees hold.** Every assertion holds, and each one fails when its rule is deliberately broken, so none passes trivially.
- **Six stricter readings fail:**
  - splinter-of links can form a cycle (P8);
  - an affiliate can take a value from above, by a detour through a splinter (P9);
  - the answer depends on which hierarchy specificity reads: the structural one, or the parent one with affiliates (P14);
  - rungs below the one that answers are never reported (P16);
  - a writer's entry can hold a `text` value that names no claim (P19, P20);
  - the source check misses differences of rung or group (P25).
- **What the finds showed:**
  - an engine link to a sub-group does preempt the writer's link to the group above it (P14);
  - one referent can become two entries that can't be merged (P4);
  - member-of, parent and resides-in links all change their answers depending on whether absence means "no" or "not known" (P30);
  - a finding can be adopted after it has been withdrawn (P28).

The Python reference implementation was tested the same day. It too accepts a cycle of splinter-of links, and it too leaves lower rungs unreported.

## Status: written, not run

- The Alloy Analyzer couldn't be downloaded where the file was written, so the file hasn't been parsed, type-checked or run. Expect to fix syntax and type errors when you first load it.
- Until shown otherwise, treat any difference between an Alloy result and a Z3 result as a fault in the translation.
- It differs from the Z3 version in five ways (all noted at the top of the file):
  - ranks are integers, so the commands use 10 bits of `Int`;
  - descent looks up four generations;
  - each resolver function takes a view;
  - the life of a finding is a separate small model;
  - a path's first stop on the walk is chosen by `firstStop`.
- Most commands use the model's test plan's scope: `for 5 but 3 Character, 2 Timeline, 6 MemberOf, 10 Int`. That is larger than the Z3 run's three of each, and will be slower.

## How to run it

1. **Install the Alloy Analyzer, version 6.** On a Mac, use the native macOS build or `brew install alloy-analyzer`. Alternatively, download the jar, which needs Java, and run it with `java -jar org.alloytools.alloy.dist.jar`. The Alloy extension for VS Code comes with its own copy.
2. **Open `macro-micro.als`,** and fix any errors it reports.
3. **Set the scope to 3** to compare with the Z3 results above. Then raise it to 4 and 5 for the checks that matter. Time grows quickly with scope.
4. **Run the commands from the Execute menu.**

**To run the Z3 version,** install the solver with `pip install z3-solver`, then run `python3 z3/macro_micro_check.py 3 120`. The arguments are the scope, then the seconds allowed for each check. The run takes about four minutes, and it rewrites `run-log.txt` and `results.json`. Between runs, the solver may pick different example traces, but the results stay the same.

**Reading the results:**
- **No counterexample found:** the claim holds in every world up to that size. That is not a proof for larger worlds.
- **Counterexample found:** a world that obeys every fact and breaks the claim. Open it as a graph, then decide whether the principle is wrong, the model lacks a rule, or the translation is wrong.
- **Instance found** (for a `run`): the situation can happen.

## Keeping it in step

- When a principle changes, change its fact or assertion here and in the Z3 version, under the same name.
- Every check must still fail when its rule is broken. The Z3 version tests this with deliberately broken copies of the rules; do the same here.
- Better still, state each principle as a predicate rather than a fact, so that a check doesn't simply restate a fact.

## Sources

- [alloytools.org](https://alloytools.org/) and its [download page](https://alloytools.org/download.html): Alloy 6, with its built-in solvers.
- [Homebrew: alloy-analyzer](https://formulae.brew.sh/formula/alloy-analyzer).
- [Practical Alloy: about Alloy](https://practicalalloy.github.io/chapters/about-alloy/index.html): running the jar, and Alloy 6's changing state.
- [University of Iowa: tools](https://homepage.cs.uiowa.edu/~tinelli/classes/181/Fall25/tools.shtml): the native Mac build, and the VS Code extension.
- [OASIS: STIX Version 2.1](https://docs.oasis-open.org/cti/stix/v2.1/stix-v2.1.html): the object model the macro-micro model is written in.
