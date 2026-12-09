import ComboInLean.Computational
import ComboInLean.Combinatorics
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! # Mathematical Approach to Counting Problems -/

/- ## Part 1: General Counting Theorems -/

theorem subsets_card (n k : ℕ) : (subsets n k).card = Nat.choose n k := by
  unfold subsets
  rw [Finset.card_powersetCard]
  rw [Finset.card_univ, Fintype.card_fin]

/- ## Part 2: Applications -/

/- ### Problem 1: Large Committee Selection
How many committees of 10 can be selected from 100 people? -/
def largeCommitteeProblem : CountingProblem (Finset (Fin 100)) :=
  {
    configurations := subsets 100 10
    valid := fun _ => true
  }

theorem largeCommitteeProblem_count :
    count largeCommitteeProblem = Nat.choose 100 10 := by
  unfold count solutions largeCommitteeProblem
  simp only [Finset.filter_true]
  exact subsets_card 100 10
