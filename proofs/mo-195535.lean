import OMAStatements.S_mo_195535
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_195535 Filter

theorem OMA.solution : type_of% @OMA.S_mo_195535.main := by
  have sum (n : ℕ) : -blockEdge n =
      1/2 * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ)+1) := by
    induction n with
    | zero => simp [blockEdge]
    | succ n ih =>
      rw [blockEdge, Finset.sum_range_succ, mul_add (1/2 : ℝ), ← ih]
      rw [one_div (2 * _), mul_inv]
      ring
  refine ⟨?_, sum, ?_⟩
  · intro k
    rw [div_eq_iff (by positivity)]
    induction k with
    | zero => norm_num [blockEdge]
    | succ k ih =>
      have recu (m : ℕ) : blockEdge (m+1) = blockEdge m - 1 / (2 * ((m : ℝ) + 1)) := rfl
      rw [Finset.sum_range_succ, ih, recu (k+1)]
      push_cast
      field_simp
      ring
  · intro M
    obtain ⟨n,h⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_gt_atTop (2*M))).exists
    exact ⟨n, by rw [sum]; linarith⟩
