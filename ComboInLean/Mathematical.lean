import Mathlib
import ComboInLean.Combinatorics

/-! # Mathematical Approach to Counting Problems
The brute-force approach outlined in `Computational.lean` becomes infeasible as
the number of possible configurations grows, so instead, we develop reusable
lemmas that allow users to construct mathematical arguments and formally prove
solutions to counting problems without explicitly enumerating configurations.

The lemmas are defined and proved below and are split into 5 general groups. -/

variable {α β : Type}


/- ## Part 1: Basic Properties -/
/- the set of solutions must be a subset of all possible configurations -/
theorem solutions_subset (p : CountingProblem α) :
    solutions p ⊆ p.configurations := by
  unfold solutions
  exact Finset.filter_subset _ _

/- the cardinality of the set of solutions must be leq to the size of the entire config space -/
theorem count_le_configurations (p : CountingProblem α) :
    count p ≤ p.configurations.card := by
  exact Finset.card_le_card (solutions_subset p)

/- if every config is valid, then the final count is equal to the size of the entire config space -/
theorem count_unconstrained (c : Finset α) :
    count { configurations := c, valid := fun _ => true } = c.card := by
  simp [count, solutions]

/- if every config is not valid, then the final count is 0 -/
theorem count_impossible (c : Finset α) :
    count { configurations := c, valid := fun _ => false } = 0 := by
  simp [count, solutions]

/- if every config satisfying p also satisfies q, then the count under p
   must be leq to the count under q -/
theorem count_monotone (c : Finset α) (p q : α → Bool)
    (h : ∀ x ∈ c, p x = true → q x = true) :
    count { configurations := c, valid := p } ≤
    count { configurations := c, valid := q } := by
  unfold count solutions
  apply Finset.card_le_card
  intro x hx
  have hx' := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx'.1, h x hx'.1 hx'.2⟩

/- if two predicates agree on every config, then their final counts
   must be equal -/
theorem count_equiv (c : Finset α) (p q : α → Bool)
    (h : ∀ x ∈ c, p x = q x) :
    count { configurations := c, valid := p } =
    count { configurations := c, valid := q } := by
  apply le_antisymm
  · apply count_monotone c p q
    intro x hx hp
    rw [← h x hx]
    exact hp
  · apply count_monotone c q p
    intro x hx hq
    rw [h x hx]
    exact hq


/- ## Part 2: Counting Principles -/
/- the count satisfying p plus the count not satisfying p must equal
   the size of the entire config space -/
theorem count_complement (c : Finset α) (p : α → Bool) :
    count { configurations := c, valid := p } +
    count { configurations := c, valid := fun x => !(p x) } = c.card := by
  unfold count solutions
  simpa using
    (Finset.card_filter_add_card_filter_not
      (s := c) (p := fun x => p x = true))

/- the count satisfying p or q plus the count satisfying both must equal
   the sum of the separate counts -/
theorem count_inclusion_exclusion (c : Finset α) (p q : α → Bool) :
    count { configurations := c, valid := fun x => p x || q x } +
    count { configurations := c, valid := fun x => p x && q x } =
    count { configurations := c, valid := p } +
    count { configurations := c, valid := q } := by
  classical
  unfold count solutions
  change
    (c.filter (fun x => (p x || q x) = true)).card +
    (c.filter (fun x => (p x && q x) = true)).card =
    (c.filter (fun x => p x = true)).card +
    (c.filter (fun x => q x = true)).card
  have hu :
      c.filter (fun x => (p x || q x) = true) =
      (c.filter (fun x => p x = true)) ∪
      (c.filter (fun x => q x = true)) := by
    ext x
    simp
    tauto
  have hi :
      c.filter (fun x => (p x && q x) = true) =
      (c.filter (fun x => p x = true)) ∩
      (c.filter (fun x => q x = true)) := by
    ext x
    simp
    tauto
  rw [hu, hi]
  exact Finset.card_union_add_card_inter _ _

/- if no config satisfies both p and q then counting configs satisfying either
   is the same as adding the separate counts -/
theorem count_addition (c : Finset α) (p q : α → Bool)
    (h : ∀ x ∈ c, ¬ (p x = true ∧ q x = true)) :
    count { configurations := c, valid := fun x => p x || q x } =
    count { configurations := c, valid := p } +
    count { configurations := c, valid := q } := by
  have hi := count_inclusion_exclusion c p q
  have hz :
      count { configurations := c,
              valid := fun x => p x && q x } = 0 := by
    calc
      _ = count { configurations := c,
                  valid := fun _ => false } := by
        apply count_equiv
        intro x hx
        cases hp : p x <;> cases hq : q x <;> simp_all
      _ = 0 := count_impossible c
  rw [hz, Nat.add_zero] at hi
  exact hi

/- the count satisfying at least one of the three predicates plus the pairwise overlaps
   must equal the sum of the separate counts plus the triple overlap -/
theorem count_inclusion_exclusion_three (c : Finset α) (p q r : α → Bool) :
    count { configurations := c, valid := fun x => p x || q x || r x } +
    count { configurations := c, valid := fun x => p x && q x } +
    count { configurations := c, valid := fun x => p x && r x } +
    count { configurations := c, valid := fun x => q x && r x } =
    count { configurations := c, valid := p } +
    count { configurations := c, valid := q } +
    count { configurations := c, valid := r } +
    count { configurations := c, valid := fun x => p x && q x && r x } := by
  have h1 := count_inclusion_exclusion c p q
  have h2 := count_inclusion_exclusion c (fun x => p x || q x) r
  have h3 := count_inclusion_exclusion c
    (fun x => p x && r x) (fun x => q x && r x)
  have hd := count_equiv c
    (fun x => (p x || q x) && r x)
    (fun x => (p x && r x) || (q x && r x)) (by
      intro x hx
      cases p x <;> cases q x <;> cases r x <;> decide)
  have ht := count_equiv c
    (fun x => (p x && r x) && (q x && r x))
    (fun x => p x && q x && r x) (by
      intro x hx
      cases p x <;> cases q x <;> cases r x <;> decide)
  rw [hd] at h2
  rw [ht] at h3
  omega


/- ## Part 3: Relationships Between Problems -/
/- if there is a bijection between the solution sets of two problems
   then their final counts must be equal -/
theorem count_bijection (p : CountingProblem α) (q : CountingProblem β)
    (f : α → β)
    (h : Set.BijOn f (↑(solutions p) : Set α) (↑(solutions q) : Set β)) :
    count p = count q := by
  classical
  unfold count
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    exact h.1 hx
  · intro x hx y hy hxy
    exact h.2.1 hx hy hxy
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := h.2.2 hy
    exact ⟨x, hx, hxy⟩


/- ## Part 4: Configuration and Constraint Cardinalities -/
/- the number of subsets of size k from n elements is n choose k -/
theorem subsets_card (n k : ℕ) : (subsets n k).card = Nat.choose n k := by
  unfold subsets
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/- each of the n positions has m choices so the number of sequences is m to the power n -/
theorem sequences_card (n m : ℕ) : (sequences n m).card = m ^ n := by
  simp [sequences]

/- if a fixed set of elements must be included then choose the remaining
   elements from those outside the required set -/
theorem count_subsets_containing (n k : ℕ) (required : Finset (Fin n))
    (h : required.card ≤ k) :
    count { configurations := subsets n k,
            valid := fun s => decide (required ⊆ s) } =
    Nat.choose (n - required.card) (k - required.card) := by
  unfold count solutions subsets
  simpa using
    (Finset.card_filter_powersetCard_subset
      required (Finset.univ : Finset (Fin n)) k
      (Finset.subset_univ required) h)

/- if every position must use an allowed symbol then each position has
   as many choices as there are symbols in the allowed set -/
theorem count_restricted_sequences (n m : ℕ) (allowed : Finset (Fin m)) :
    count { configurations := sequences n m,
            valid := fun s => decide (∀ i : Fin n, s i ∈ allowed) } =
    allowed.card ^ n := by
  sorry

/- the number of sequences with fixed symbol counts is the factorial of the length
   divided by the product of the factorials of those counts -/
theorem count_multinomial {n m : ℕ} (ks : Fin m → ℕ)
    (h : Finset.univ.sum ks = n) :
    count { configurations := sequences n m,
            valid := fun s => decide (∀ a : Fin m,
              SeqConstraint.exactlyK s a (ks a) = true) } =
    n.factorial / (Finset.univ.prod (fun a : Fin m => (ks a).factorial)) := by
  sorry


/- ## Part 5: Distinct Outcomes -/
/- mapping solutions to outcomes cannot produce more outcomes than solutions -/
theorem countDistinct_le [DecidableEq β] (p : CountingProblem α) (f : α → β) :
    countDistinct p f ≤ count p := by
  unfold countDistinct outcomes count
  exact Finset.card_image_le

/- if different solutions give different outcomes then the number of distinct
   outcomes must equal the number of solutions -/
theorem countDistinct_eq_of_injective [DecidableEq β]
    (p : CountingProblem α) (f : α → β)
    (h : Set.InjOn f (↑(solutions p) : Set α)) :
    countDistinct p f = count p := by
  unfold countDistinct outcomes count
  apply Finset.card_image_of_injOn
  exact h

/- if a proposed set contains exactly the outcomes produced by valid configs
   then it is equal to the set of outcomes -/
theorem outcomes_eq [DecidableEq β] (p : CountingProblem α) (f : α → β)
    (t : Finset β)
    (h : ∀ y, y ∈ t ↔ ∃ x ∈ solutions p, f x = y) :
    outcomes p f = t := by
  ext y
  rw [h y]
  exact Finset.mem_image
