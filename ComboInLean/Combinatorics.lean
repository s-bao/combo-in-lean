import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-! # General Counting Framework  -/

/- ## Part 1: General Representation of a Finite Counting Problem
We start by defining a general framework for representing counting problems.
Each problem consists of a finite set of possible configurations and a
Boolean predicate specifying which configurations are valid. -/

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

#eval count evenProblem -- 3


/- ## Part 2: Defining Reusable Configurations
To populate the `configurations` field of a CountingProblem, we introduce two
common types of configurations:
- Sequences: How many ways can I arrange or assign objects to positions?
- Subsets: How many ways can I select objects from a collection?
Below, we define functions that generate all possible configs of each type. -/

/- ### Sequences
Generate all sequences of length n, with k possible choices for each position.
Repetition is allowed. -/
def sequences (n k : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ

def exampleSequence : Fin 3 → Fin 2 :=
  fun i => if i.val = 1 then 1 else 0

example : exampleSequence ∈ sequences 3 2 := by
  unfold sequences
  exact Finset.mem_univ exampleSequence

#eval (sequences 3 2).card -- 2 x 2 x 2 = 8

/- ### Subsets
Generate all subsets of size k from a collection of n distinct items.
Order does not matter, and repetition is not allowed. -/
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


/- ## Part 3: Defining Reusable Constraints
To specify the `valid` field of a CountingProblem, we define common Boolean
predicates on sequences and subsets. These can be combined to express the
constraints of a particular problem. -/

/- ### Part 3a: Defining Constraints -/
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
