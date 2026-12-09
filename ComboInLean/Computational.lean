import ComboInLean.Combinatorics

/-! # Computational Approach to Counting Problems

This module models and counts finite combinatorial problems using
configurations, validity predicates, and reusable constraints. -/

/- ## Problem 1: Committee Selection
How many committees of four can be selected from ten people if Alice and Bob
refuse to be on the committee together?

Reformulation - Represent the ten people as elements of Fin 10, with Alice = 0
and Bob = 1. Select a subset of size four that does not contain both 0 and 1. -/
def committeeProblem : CountingProblem (Finset (Fin 10)) :=
  {
    configurations := subsets 10 4
    valid := fun s => SubsetConstraint.notBoth s 0 1
  }

#eval count committeeProblem -- 182

/- ## Problem 2: Word Rearrangement
How many distinct ways can you rearrange BOBA?

Reformulation - Let B = 0, O = 1, A = 1. Generate sequences of length four
where 0 appears twice, 1 appears once, and 2 appears once. -/
def bobaProblem : CountingProblem (Fin 4 → Fin 3) :=
  {
    configurations := sequences 4 3
    valid := fun word =>
      SeqConstraint.exactlyK word 0 2 &&
      SeqConstraint.exactlyK word 1 1 &&
      SeqConstraint.exactlyK word 2 1
  }

#eval count bobaProblem -- 12

/- ## Problem 3: Nonnegative Integer Solutions
How many ordered pairs of nonnegative integers (x_0, x_1) satisfy x_0 + x_1 = 5?

Reformulation - Let x_0, x_1 be elements of Fin 6 and require their sum to be 5.
This solution doesn't use of the defined sequence constraints. -/
def sumToFiveProblem : CountingProblem (Fin 2 → Fin 6) :=
  {
    configurations := sequences 2 6
    valid := fun s => (s 0).val + (s 1).val == 5
  }

#eval count sumToFiveProblem -- 6

/- ## Problem 4: Balls and Buckets
How many ways can five distinguishable balls be distributed among three
distinguishable buckets if every bucket must contain at least one ball?

Reformulation - Represent the five balls as elements of Fin 5 and the three
buckets as elements of Fin 3. A sequence assigns each ball to a bucket.
Require each bucket to appear at least once in the sequence. -/
def ballsAndBucketsProblem : CountingProblem (Fin 5 → Fin 3) :=
  {
    configurations := sequences 5 3
    valid := fun s =>
      !(SeqConstraint.exactlyK s 0 0) &&
      !(SeqConstraint.exactlyK s 1 0) &&
      !(SeqConstraint.exactlyK s 2 0)
  }

#eval count ballsAndBucketsProblem -- 150

/- ## Problem 5: AMC 8 Problem 8
Bag A contains three chips labeled 1, 3, and 5. Bag B contains three chips
labeled 2, 4, and 6. If one chip is drawn from each bag, how many different
values are possible for the sum of the two numbers of the chips?

Reformulation - Represent each draw as a sequence of length two over Fin 3.
The first entry selects a chip from Bag A, and the second entry selects a chip
from Bag B. Then map each sequence to original labels, compute sum, and count. -/
def randomChipProblem : CountingProblem (Fin 2 → Fin 3) :=
  {
    configurations := sequences 2 3
    valid := fun _ => true
  }

#eval countDistinct randomChipProblem (fun s =>
  let a := 2 * (s 0).val + 1
  let b := 2 * (s 1).val + 2
  a + b)
-- 5


-- /-
-- Problem: How many distinct ways can you rearrange MISSISSIPPI?
-- Let M = 0, I = 1, S = 2, P = 3
-- -/
-- def mississippiProblem : CountingProblem (Fin 11 → Fin 4) :=
--   {
--     configurations := sequences 11 4
--     valid := fun word =>
--       SeqConstraint.exactlyK word 0 1 &&
--       SeqConstraint.exactlyK word 1 4 &&
--       SeqConstraint.exactlyK word 2 4 &&
--       SeqConstraint.exactlyK word 3 2
--   }

-- #eval count mississippiProblem
-- -- 182
