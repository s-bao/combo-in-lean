import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-! # Combinatorial counting

This module defines finite counting problems, sequence and subset
configurations, and reusable constraints on them. -/

/- ## PART 1: general structure representing a finite counting problem -/
structure CountingProblem (α : Type) where
  configurations : Finset α
  valid : α → Bool

def solutions (p : CountingProblem α) : Finset α :=
  p.configurations.filter (fun x => p.valid x = true)

def count (p : CountingProblem α) : ℕ :=
  (solutions p).card

def outcomes {α β : Type} [DecidableEq β]
    (p : CountingProblem α) (f : α → β) : Finset β :=
  (solutions p).image f

def countDistinct {α β : Type} [DecidableEq β]
    (p : CountingProblem α) (f : α → β) : ℕ :=
  (outcomes p f).card

-- example
def evenProblem : CountingProblem ℕ :=
  {
    configurations := {1, 2, 3, 4, 5, 6}
    valid := fun n => n % 2 == 0
  }

#eval count evenProblem

/- ## PART 2: reusable configurations that are common in counting problems
sequences: n slots, m choices with replacement for each slot, so total number
of sequences is m^n -/
def sequences (n m : ℕ) : Finset (Fin n → Fin m) :=
  Finset.univ

def exampleSequence : Fin 3 → Fin 2 :=
  fun i => if i.val = 1 then 1 else 0

example : exampleSequence ∈ sequences 3 2 := by
  unfold sequences
  exact Finset.mem_univ exampleSequence

#eval (sequences 3 2).card -- 2 x 2 x 2 = 9

-- subsets: n total "items", want a collection of k of them (no repeats)
def subsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard k

def exampleSubset : Finset (Fin 3) := {1,2}

example : exampleSubset ∈ subsets 3 2 := by
  unfold subsets
  rw [Finset.mem_powersetCard]
  constructor
  · -- show that exampleSubset ⊆ Finset.univ
    exact Finset.subset_univ exampleSubset
  · -- show that exampleSubset.card = 2
    unfold exampleSubset
    decide

#eval (subsets 3 2).card -- 3

/- ## PART 3: define general, reusable constraints -/
namespace SeqConstraint
private def positions {n m : ℕ} (s : Fin n → Fin m)
    (a : Fin m) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => s i = a)

def exactlyK {n m : ℕ} (s : Fin n → Fin m) (a : Fin m) (k : ℕ) : Bool :=
  let occurrences := (positions s a).card
  occurrences == k

def nonAdjacent {n m : ℕ} (s : Fin n → Fin m) (a : Fin m) (b : Fin m) : Bool :=
  let a_positions := (positions s a).image (fun i => i.val)
  let b_positions := (positions s b).image (fun i => i.val)
  let a_shifted := a_positions.image (fun i => i + 1)
  let b_shifted := b_positions.image (fun i => i + 1)
  decide (Disjoint a_shifted b_positions) &&
  decide (Disjoint b_shifted a_positions)

def allDistinct {n m : ℕ} (s : Fin n → Fin m) : Bool :=
  let indices : Finset (Fin n) := Finset.univ
  let covered : Finset (Fin m) := indices.image s
  covered.card == n
end SeqConstraint

namespace SubsetConstraint
def contains {n : ℕ} (s : Finset (Fin n)) (a : Fin n) : Bool :=
  decide (a ∈ s)

def notBoth {n : ℕ} (s : Finset (Fin n)) (a b : Fin n) : Bool :=
  !(contains s a && contains s b)
end SubsetConstraint
