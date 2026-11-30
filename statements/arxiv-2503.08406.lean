import Mathlib

/-!
# On resilient hypergraphs

Authors: Peter Frankl, Jian Wang
Source: https://arxiv.org/abs/2503.08406  (full text https://arxiv.org/html/2503.08406)

Theorem 1.9 (one of the paper's main results, highlighted in the abstract as "a considerable improvement on the known
upper bounds for s ≥ 3"): let `m(3,s)` be the maximum number of edges of a 2-resilient 3-graph with matching number `s`.
Then `m(3,s) ≤ (73/6) s³ + 50` for `s ≥ 3`, and `m(3,s) ≤ (73/6) s³` for `s ≥ 21`.

Conventions: a `k`-graph on `[n]` is a finite set of `k`-subsets of `Fin n`; the matching number is the maximum size of a
family of pairwise disjoint edges; a family is `t`-resilient if deleting any set of at most `t` vertices
(i.e. keeping the edges disjoint from it) does not decrease the matching number.
-/

namespace OMA.S_arxiv_2503_08406

/-- The matching number: the maximum number of pairwise disjoint members of the family `F`. -/
noncomputable def matchingNumber {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : ℕ :=
  open scoped Classical in
  ((F.powerset).filter (fun M : Finset (Finset α) => (M : Set (Finset α)).PairwiseDisjoint id)).sup Finset.card

/-- `F` is `t`-resilient: omitting any `T` with at most `t` vertices (keeping the edges disjoint from `T`)
does not decrease the matching number. -/
def IsResilient {α : Type*} [DecidableEq α] (t : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ X : Finset α, X.card ≤ t → matchingNumber (F.filter (fun e => Disjoint e X)) = matchingNumber F

/-- Theorem 1.9: every 2-resilient 3-graph `T` on `[n]` with matching number `s ≥ 3` has at most
`(73/6) s³ + 50` edges, and at most `(73/6) s³` edges if moreover `s ≥ 21`. -/
theorem main : ∀ (n : ℕ) (T : Finset (Finset (Fin n))) (s : ℕ), 3 ≤ s →
    (∀ e ∈ T, e.card = 3) → matchingNumber T = s → IsResilient 2 T →
    ((T.card : ℝ) ≤ 73 / 6 * (s : ℝ) ^ 3 + 50 ∧
      (21 ≤ s → (T.card : ℝ) ≤ 73 / 6 * (s : ℝ) ^ 3)) := by
  sorry

end OMA.S_arxiv_2503_08406
