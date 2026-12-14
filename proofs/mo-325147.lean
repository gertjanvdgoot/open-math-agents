import OMAStatements.S_mo_325147
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_325147.main := by
  have count (n : ℕ) (v : Fin n) : (∑ i : Fin n, if i = v then 0 else (1 : ℕ)) = n - 1 := by
    have eq (i : Fin n) : (if i = v then 0 else (1 : ℕ)) = if i ≠ v then 1 else 0 := by split <;> simp_all
    simp_rw [eq]
    have f : univ.filter (fun i => i ≠ v) = univ.erase v := by ext; simp
    rw [← Finset.sum_filter, f]
    simp [card_erase_of_mem]
  constructor
  · intro n c v h
    by_contra! e
    have le : ∑ i, c i ≤ ∑ i, if i = v then 0 else (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · subst i; omega
      · have := e.2 i (by assumption); omega
    rw [count] at le
    have := v.isLt
    omega
  · intro n v
    exact ⟨_, count n v, by simp, fun u => by split <;> decide⟩
