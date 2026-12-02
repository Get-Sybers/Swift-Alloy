# Changelog

All notable changes to this repository are recorded here.

## [Unreleased]

- Add the Swift package: a CDCL SAT solver (`SATSolver`), circuits and finite-domain integers (`Circuits`), the rules
  of principles 0.3.0 ported from the Z3 version under the same names (`MacroMicro`), and the `mmcheck` command, with
  a time limit per check and for the run.
- Add tests: the solver and circuits against enumeration, and every check's verdict against
  `Tests/MacroMicroTests/testdata/verdicts.goldens.json`.
- Add `scripts/fetch-comparison-tools.sh`, which fetches Java 21, Alloy 6.2.0 and Z3 5.4.1 pinned by SHA-256, and
  `scripts/run-alloy.sh`, which runs each Alloy command under a time limit.
- Fix `macro-micro.als` so it loads in Alloy 6.2.0: rename the fields named by the keywords `run`, `since` and `until`,
  and bracket the calls of `up`.
- Fix the scopes of the Alloy commands: name the scope of every kind, since `for N` alone bounds all objects together
  and the exact scope that `util/ordering` gives `Level` contradicted `#Level = 7`, which made every command vacuous.
- Move the life of a finding (P28) to `life-of-a-finding.als`, since a var signature makes every command temporal.
- Compress the Alloy ranks to the weights 36, 18, 6, 3 and 1, which keep their order, and use 8 bits of `Int`.

### Results

- Swift, scope 3, 120 s per check: the same verdict as the Z3 version on every check, find, broken rule and step of the
  life of a finding; the source-check trace reaches the time limit in both.
- Swift, scopes 4 and 5, 600 s per check: 29 of the 33 checks and finds finish at scope 5;
  `NoCycles (lexicon, analytic, parentage, splinter)` and `UnknownNeverFilled` finish at scope 4,
  `EveryPathAccounted` at scope 3, and the source-check trace at scope 2.
- Alloy 6.2.0, scope 3: `life-of-a-finding.als` agrees with the Z3 and Swift versions; the static model does not finish
  translating within 300 s per command.
