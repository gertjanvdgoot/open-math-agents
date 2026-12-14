import OMAStatements.S_mo_307078
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Max

open Polynomial Filter

theorem OMA.solution : type_of% @OMA.S_mo_307078.main := by
  constructor
  · intro P h
    have hd : 0 < P.degree := natDegree_pos_iff_degree_pos.mp h.pos
    have hd' : 0 < (P.comp (-X)).degree := by simp [hd]
    have hc : (P.comp (-X)).leadingCoeff = -P.leadingCoeff := by
      simp [h.neg_one_pow]
    rcases le_total 0 P.leadingCoeff with hp|hp
    · obtain ⟨x,hx⟩ := ((P.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos hd'
        (by rw [hc]; exact neg_nonpos.mpr hp) |>.eventually (eventually_le_atBot 0)).exists
      obtain ⟨y,hy⟩ := ((P.tendsto_atTop_of_leadingCoeff_nonneg hd hp).eventually
        (eventually_ge_atTop 0)).exists
      simp at hx
      exact intermediate_value_univ₂ P.continuous continuous_const hx hy
    · obtain ⟨x,hx⟩ := ((P.comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg hd'
        (by rw [hc]; exact neg_nonneg.mpr hp) |>.eventually (eventually_ge_atTop 0)).exists
      obtain ⟨y,hy⟩ := ((P.tendsto_atBot_of_leadingCoeff_nonpos hd hp).eventually
        (eventually_le_atBot 0)).exists
      simp at hx
      exact intermediate_value_univ₂ P.continuous continuous_const hy hx
  · rintro R _ _ _ P hP ⟨x,hx⟩
    let s := P.roots.toFinset
    have mem (y : R) : y ∈ s ↔ P.eval y = 0 := by
      simp [s,mem_roots hP,IsRoot]
    have ne : s.Nonempty := ⟨x,(mem x).mpr hx⟩
    have root := (mem _).mp (s.min'_mem ne)
    have small (y : R) (hy : P.eval y = 0) := s.min'_le y ((mem y).mpr hy)
    exact ⟨_, ⟨root,small⟩, fun y hy => le_antisymm (hy.2 _ root) (small y hy.1)⟩
