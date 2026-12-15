import ComboInLean.Mathematical

/-! # Examples of Mathematical Counting Proofs
We now revisit some of our counting problems from the computational
approach, but this time, we apply the mathematical lemmas to prove that a
proposed answer is correct. -/

namespace MathematicalExamples

/- ## Problem 1: Large Committee Selection
How many committees of ten can be selected from one hundred people? -/
def largeCommitteeProblem : CountingProblem (Finset (Fin 100)) :=
  { configurations := subsets 100 10, valid := fun _ => true }

theorem largeCommitteeProblem_solution : count largeCommitteeProblem = 17310309456440 := by
  unfold largeCommitteeProblem
  -- every committee is valid so just choose ten people from one hundred
  rw [count_unconstrained, subsets_card]
  -- evaluate the binomial coefficient using ten descending factors
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial]

/- ## Problem 2: Small Committee Selection w/ Constraint (Alice/Bob Separate)
How many committees of four can be selected from ten people if Alice and Bob
refuse to be on the committee together? -/
def committeeProblem : CountingProblem (Finset (Fin 10)) :=
  { configurations := subsets 10 4,
    valid := fun s => SubsetConstraint.notBoth s 0 1 }

theorem committeeProblem_solution : count committeeProblem = 182 := by
  unfold committeeProblem
  -- start with valid committees plus forbidden committees equals the total
  have hsplit := count_complement (subsets 10 4)
    (fun s => SubsetConstraint.notBoth s 0 1)
  rw [subsets_card] at hsplit
  -- express the forbidden condition as requiring both alice and bob
  have hforbidden (s : Finset (Fin 10)) :
      (!(SubsetConstraint.notBoth s 0 1)) =
        decide (({0, 1} : Finset (Fin 10)) ⊆ s) := by
    simp [SubsetConstraint.notBoth, SubsetConstraint.contains,
      Finset.insert_subset_iff, Finset.singleton_subset_iff]
  -- rewrite the forbidden count into the form our counting lemma expects
  have hcounts := count_equiv (subsets 10 4)
    (fun s => !(SubsetConstraint.notBoth s 0 1))
    (fun s => decide (({0, 1} : Finset (Fin 10)) ⊆ s))
    (fun s _ => hforbidden s)
  rw [hcounts] at hsplit
  -- alice and bob occupy two spots so choose two more people from the other eight
  have hbad :
      count { configurations := subsets 10 4,
              valid := fun s =>
                decide (({0, 1} : Finset (Fin 10)) ⊆ s) } = 28 := by
    rw [count_subsets_containing 10 4
      ({0, 1} : Finset (Fin 10)) (by decide)]
    decide
  rw [hbad] at hsplit
  -- count all committees without the restriction
  have htotal : Nat.choose 10 4 = 210 := by decide
  rw [htotal] at hsplit
  -- subtract the 28 forbidden committees from the 210 total
  omega

/- ## Problem 3: Small Word Rearrangement (BOBA)
How many distinct ways can you rearrange BOBA? -/
def bobaProblem : CountingProblem (Fin 4 → Fin 3) :=
  { configurations := sequences 4 3,
    valid := fun s => SeqConstraint.exactlyK s 0 2 &&
      SeqConstraint.exactlyK s 1 1 && SeqConstraint.exactlyK s 2 1 }

theorem bobaProblem_solution : count bobaProblem = 12 := by
  unfold bobaProblem
  -- collect the required counts for b and o and a into one condition
  have hcounts := count_equiv (sequences 4 3)
    (fun s => SeqConstraint.exactlyK s 0 2 &&
      SeqConstraint.exactlyK s 1 1 && SeqConstraint.exactlyK s 2 1)
    (fun s => decide (∀ a : Fin 3,
      SeqConstraint.exactlyK s a (![2, 1, 1] a) = true)) (by
      intro s _
      simp [Fin.forall_fin_succ, Bool.and_assoc])
  rw [hcounts]
  -- divide the arrangements of four letters by the rearrangements of the two bs
  rw [count_multinomial (n := 4) ![2, 1, 1] (by decide)]
  decide

/- ## Problem 4: Large Word Rearrangement (MISSISSIPPI)
How many distinct ways can you rearrange MISSISSIPPI? -/
def mississippiProblem : CountingProblem (Fin 11 → Fin 4) :=
  { configurations := sequences 11 4,
    valid := fun word => SeqConstraint.exactlyK word 0 1 &&
      SeqConstraint.exactlyK word 1 4 && SeqConstraint.exactlyK word 2 4 &&
      SeqConstraint.exactlyK word 3 2 }

theorem mississippiProblem_solution : count mississippiProblem = 34650 := by
  unfold mississippiProblem
  -- collect the required counts for m and i and s and p into one condition
  have hcounts := count_equiv (sequences 11 4)
    (fun s => SeqConstraint.exactlyK s 0 1 &&
      SeqConstraint.exactlyK s 1 4 && SeqConstraint.exactlyK s 2 4 &&
      SeqConstraint.exactlyK s 3 2)
    (fun s => decide (∀ a : Fin 4,
      SeqConstraint.exactlyK s a (![1, 4, 4, 2] a) = true)) (by
      intro s _
      simp [Fin.forall_fin_succ, Bool.and_assoc])
  rw [hcounts]
  -- divide the arrangements of eleven letters by rearrangements of equal letters
  rw [count_multinomial (n := 11) ![1, 4, 4, 2] (by decide)]
  decide

/- ## Problem 5: Nonnegative Integer Solutions
How many ordered pairs of nonnegative integers (x_0, x_1) satisfy x_0 + x_1 = 5? -/
def sumToFiveProblem : CountingProblem (Fin 2 → Fin 6) :=
  { configurations := sequences 2 6,
    valid := fun s => (s 0).val + (s 1).val == 5 }

theorem sumToFiveProblem_solution : count sumToFiveProblem = 6 := by
  let q : CountingProblem (Fin 6) :=
    { configurations := Finset.univ,
      valid := fun _ => true }
  have hb : count sumToFiveProblem = count q := by
    apply count_bijection sumToFiveProblem q (fun s => s 0)
    constructor
    -- show that the map sends solutions to solutions
    · intro s hs
      simp [q, solutions]
    constructor
    -- show injectivity
    · intro s hs t ht heq
      have hs' : (s 0).val + (s 1).val = 5 := by
        simpa [sumToFiveProblem, solutions, sequences] using hs
      have ht' : (t 0).val + (t 1).val = 5 := by
        simpa [sumToFiveProblem, solutions, sequences] using ht
      change s 0 = t 0 at heq
      have h0 : (s 0).val = (t 0).val :=
        congrArg Fin.val heq
      have h1 : (s 1).val = (t 1).val := by
        omega
      funext i
      fin_cases i
      · exact heq
      · exact Fin.ext h1
    -- show surjectivity
    · intro a ha
      let b : Fin 6 := ⟨5 - a.val, by omega⟩
      let s : Fin 2 → Fin 6 := fun i =>
        if i = 0 then a else b
      refine ⟨s, ?_, ?_⟩
      · simp [s, b, sumToFiveProblem, solutions, sequences]
        ; omega
      · simp [s]
  rw [hb]
  unfold q
  rw [count_unconstrained]
  simp

/- ## Problem 6: AMC 8 Problem 8
Bag A contains three chips labeled 1, 3, and 5. Bag B contains three chips
labeled 2, 4, and 6. If one chip is drawn from each bag, how many different
values are possible for the sum of the two numbers on the chips? -/
def chipProblem : CountingProblem (Fin 2 → Fin 3) :=
  { configurations := sequences 2 3, valid := fun _ => true }

def chipSum (s : Fin 2 → Fin 3) : ℕ :=
  (2 * (s 0).val + 1) + (2 * (s 1).val + 2)

theorem chipProblem_solution : countDistinct chipProblem chipSum = 5 := by
  -- identify the possible sums instead of counting the pairs of chips
  have hsums : outcomes chipProblem chipSum = {3, 5, 7, 9, 11} := by
    apply outcomes_eq
    intro y
    constructor
    · intro hy
      -- give a pair of chips that produces each listed sum
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact ⟨![0, 0], by simp [solutions, chipProblem, sequences], by decide⟩
      · exact ⟨![0, 1], by simp [solutions, chipProblem, sequences], by decide⟩
      · exact ⟨![0, 2], by simp [solutions, chipProblem, sequences], by decide⟩
      · exact ⟨![1, 2], by simp [solutions, chipProblem, sequences], by decide⟩
      · exact ⟨![2, 2], by simp [solutions, chipProblem, sequences], by decide⟩
    · rintro ⟨s, _, rfl⟩
      -- the two chip indices force the sum to be one of the five listed values
      have ha := (s 0).isLt
      have hb := (s 1).isLt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      dsimp [chipSum]
      omega
  -- count the five distinct sums
  unfold countDistinct
  rw [hsums]
  decide

end MathematicalExamples
