/*
   life-of-a-finding.als: the life of an engine finding (P28) over steps, in Alloy 6's changing state. It is apart from
   macro-micro.als because a var signature makes every command of a module temporal.
*/
module life_of_a_finding

sig Analytic {}                               // the analytic a finding is credited to
sig LifeFinding { by: one Analytic }          // an engine finding of any kind: a link, a claim or a candidate
var sig LRevoked in LifeFinding {}            // withdrawn (revoked)
var sig LAdopted in LifeFinding {}            // adopted by the writer
var sig Passing in Analytic {}                // analytics whose latest control run passes

pred stutter { LRevoked' = LRevoked and LAdopted' = LAdopted and Passing' = Passing }
pred adopt[f: LifeFinding] { f not in LAdopted and LAdopted' = LAdopted + f and LRevoked' = LRevoked and Passing' = Passing }
pred withdraw[f: LifeFinding] { LRevoked' = LRevoked + f and LAdopted' = LAdopted and Passing' = Passing }
pred rerunPass[a: Analytic] { Passing' = Passing + a and LRevoked' = LRevoked and LAdopted' = LAdopted }
pred rerunFail[a: Analytic] { Passing' = Passing - a and LRevoked' = LRevoked and LAdopted' = LAdopted }

fact LifeTrace {
  no LRevoked and no LAdopted
  always (stutter or (some f: LifeFinding | adopt[f] or withdraw[f]) or (some a: Analytic | rerunPass[a] or rerunFail[a]))
}
fun Counting: set LifeFinding { { f: LifeFinding | f not in LRevoked and f not in LAdopted and f.by in Passing } }

/* W1: a withdrawn finding never counts again. W2: a finding from a failing analytic counts nowhere.
   W3: adoption happens once in every trace. W4: an adopted finding stops counting as the engine's. */
assert WithdrawnNeverCountsAgain { always (all f: LifeFinding | f in LRevoked implies always f not in Counting) }
assert FailingNeverCounts { always (all f: LifeFinding | f.by not in Passing implies f not in Counting) }
assert AdoptionHappensOnce { always (all f: LifeFinding | adopt[f] implies after always not adopt[f]) }
assert AdoptedStopsCounting { always (all f: LifeFinding | f in LAdopted implies f not in Counting) }
/* Observations (expected to be satisfiable): a finding skipped while its analytic fails, not withdrawn, counts again
   when the analytic recovers; a finding can be adopted after it was withdrawn (the build warns). */
run SkippedThenCountsAgain { some f: LifeFinding | eventually (f.by not in Passing and f not in LRevoked and eventually f in Counting) } for 3 but 1..10 steps
run AdoptedAfterWithdrawn { some f: LifeFinding | eventually (f in LRevoked and eventually adopt[f]) } for 3 but 1..10 steps
check WithdrawnNeverCountsAgain for 3 but 1..10 steps
check FailingNeverCounts for 3 but 1..10 steps
check AdoptionHappensOnce for 3 but 1..10 steps
check AdoptedStopsCounting for 3 but 1..10 steps
