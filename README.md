# Formalizing Enumerative Counting Problems in Lean

Project repo: [https://github.com/s-bao/combo-in-lean](https://github.com/s-bao/combo-in-lean)

This project aims to construct a framework for formalizing enumerative counting problems, similar to those found in the competition math space. We start by representing counting problems in Lean, then look at two approaches to solving them: computing the answer by exhaustive enumeration (we call this the computational approach) and constructing a mathematical proof (we call this the mathematical approach).

The main contribution is a general framework for representing counting problems and a collection of reusable counting lemmas. For example, `count_complement` relates the valid and invalid counts to the total number of configurations, `count_bijection` proves that problems with a bijection between their solution sets have equal counts, and `count_multinomial` expresses the number of sequences with fixed symbol counts as a factorial formula. The examples show how these lemmas can be applied to different problems.

## General counting framework

We start by defining a general framework for representing a counting problem in [Combinatorics.lean](ComboInLean/Combinatorics.lean). Each problem consists of a finite set of possible configurations and a Boolean predicate specifying which configurations are valid.

```lean
structure CountingProblem (α : Type) where
  configurations : Finset α
  valid : α → Bool
```

`solutions` filters the configurations to those satisfying `valid`, and `count` takes the cardinality of that set.

To populate the `configurations` field, we introduce two common types of configurations:

- **Sequences** generate arrangements of length `n`, with `k` possible choices for each position. They are represented as functions `Fin n → Fin k`, so positions are distinguished and repetition is allowed.
- **Subsets** select `k` elements from a collection of `n` distinct items. They use `Finset`, so order does not matter and repetition is not allowed.

These choices let us model words and ball assignments as sequences, and committees as subsets. 

To populate the `valid` field, we define common Boolean predicates on sequences and subsets. For sequences, `exactlyK` specifies how many times a symbol appears, `nonAdjacent` prevents two symbols from appearing next to each other, and `allDistinct` requires all entries to be different. For subsets, `contains` requires a given element to be selected, and `notBoth` prevents two given elements from being selected together. These constraints can be evaluated and combined to express the conditions of a particular problem.

## Computational approach to counting problems

With our general counting framework, we can now model and solve concrete counting problems by enumerating all possible configurations and counting those that satisfy the constraints. This is essentially a brute-force approach to counting, developed in [Computational.lean](ComboInLean/Computational.lean).

As an example, suppose we want to answer "How many committees of four can be selected from ten people if Alice and Bob
refuse to be on the committee together?" To arrive at the solution, we can represent the ten people as elements of `Fin 10` with Alice = `0` and Bob = `1`, and we want to select a subset of size four that does not contain both. The problem can be modeled as follows:

```lean
def committeeProblem : CountingProblem (Finset (Fin 10)) :=
  { configurations := subsets 10 4,
    valid := fun s => SubsetConstraint.notBoth s 0 1 }

#eval count committeeProblem -- 182
```

We use the same process to model BOBA rearrangements, ball distributions, integer solutions, and chip sums. These examples can all be found in [Computational.lean](ComboInLean/Computational.lean).

## Mathematical approach to counting problems

The brute-force approach becomes infeasible as the number of possible configurations grows, so instead, we develop reusable lemmas that allow users to construct mathematical arguments and formally prove solutions to counting problems without explicitly enumerating configurations.

These lemmas are defined in [Mathematical.lean](ComboInLean/Mathematical.lean) and split into five groups: basic properties, counting principles, relationships between problems, configuration and constraint cardinalities, and distinct outcomes.

For example, `count_complement` separates valid and invalid cases, and `subsets_card` gives a binomial coefficient. `count_equiv` rewrites validity conditions into forms expected by other lemmas.

## Examples of mathematical counting proofs

We now revisit some of our counting problems from the computational approach, but this time, we apply the mathematical lemmas to prove that a proposed answer is correct. [Examples.lean](ComboInLean/Examples.lean) contains these proofs, along with larger problems to demonstrate the mathematical approach.

| Problem | Counting argument | Answer |
| --- | --- | --- |
| Four-person committee from ten people with Alice and Bob separated | subtract committees containing both | 182 |
| BOBA and MISSISSIPPI rearrangements | multinomial coefficients | 12 and 34650 |
| Five balls in three nonempty buckets | inclusion–exclusion on empty buckets | 150 |
| Nonnegative pairs summing to five | bijection with the six first-coordinate choices | 6 |
| Distinct chip sums | identify the set of attainable sums | 5 |
| Ten-person committee from one hundred people | a binomial coefficient | 17310309456440 |

The BOBA and MISSISSIPPI proofs are good examples to show how the lemmas can be reused. Both use `count_equiv` to express the letter counts, then apply `count_multinomial`. Only the word length and multiplicities change, so the same argument applies to other word rearrangement problems. In each proof, `hcounts` is the equality obtained from `count_equiv`, and the final steps are:

```lean
-- boba
rw [hcounts]
rw [count_multinomial (n := 4) ![2, 1, 1] (by decide)]
decide

-- mississippi
rw [hcounts]
rw [count_multinomial (n := 11) ![1, 4, 4, 2] (by decide)]
decide
```

Here, `n` is the word length and the vector gives the required letter counts. The same general lemma handles both problems.

## Using the framework

A user can follow the same process for a new problem: define the configurations and constraints, use `#eval count` or `#eval countDistinct` for a small instance, and construct a proof using the mathematical lemmas.

## Use of GPT

I used GPT to generate all of the proofs in this project, including the general counting lemmas and the example solutions, and to help debug Lean errors.

## Next steps

The next steps are to complete `count_restricted_sequences` and `count_multinomial`, which still use `sorry`, and build out the framework with more reusable lemmas and other counting methods. Adding lemmas for common constraints and arguments would reduce repeated work and make it simpler to construct counting proofs for new problems. More examples, including ones using the nonadjacency and distinctness constraints, would help identify which additional lemmas would be useful.
