import OMAStatements.S_mo_511336
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open Matrix Module

namespace TraceGap

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

lemma dim : finrank ℝ (LinearMap.ker (traceLinearMap (Fin 2) ℝ ℂ)) = 6 := by
  let f := traceLinearMap (Fin 2) ℝ ℂ
  have hf : Function.Surjective f := by
    intro z
    refine ⟨!![z,0;0,0], ?_⟩
    simp [f, trace, Fin.sum_univ_two]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_matrix, Complex.finrank_real_complex] at h
  simp at h
  change finrank ℝ (LinearMap.ker f) = 6
  omega

end TraceGap

open TraceGap

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_511336.main := by
  rintro ⟨H,ht,hb,hd⟩
  let K := LinearMap.ker (traceLinearMap (Fin 2) ℝ ℂ)
  have hk : finrank ℝ K = 6 := dim
  have incl : H ≤ K := fun X hX => ht X hX
  have miss : ¬ K ≤ H := by
    intro h
    have := Submodule.finrank_mono h
    omega
  obtain ⟨Z,hZ,nZ⟩ := Set.not_subset.mp (show ¬ (K : Set M) ⊆ H from miss)
  have outside (X Y : M) (hx : X ∈ K) (nx : X ∉ H) (hy : Y ∈ K) :
      X * Y - Y * X ∈ H := by
    let L := H ⊔ Submodule.span ℝ {X}
    have hl : H < L := lt_of_le_of_ne le_sup_left (by
      intro e
      exact nx (e.symm ▸ (show X ∈ L from Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self X))))
    have eq : L = K := Submodule.eq_of_le_of_finrank_le
      (sup_le incl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))) (by
        have := Submodule.finrank_lt_finrank_of_lt hl
        omega)
    have decomp (T : M) (hT : T.trace = 0) : ∃ r : ℝ, T - r • X ∈ H := by
      have m : T ∈ L := eq.symm ▸ (show T ∈ K from hT)
      obtain ⟨A,hA,B,hB,e⟩ := Submodule.mem_sup.mp m
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hB
      exact ⟨r, by rw [← e, add_sub_cancel_right]; exact hA⟩
    change X.trace = 0 at hx
    change Y.trace = 0 at hy
    obtain ⟨r,hr⟩ := decomp (Complex.I • X) (by simp [hx])
    let c : ℂ := Complex.I - r
    have hc : c ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp [c] at this
    have m : c • X ∈ H := by
      rw [show c • X = Complex.I • X - r • X by
        ext i j; simp [c, Complex.real_smul, sub_mul]]
      exact hr
    obtain ⟨s,hs⟩ := decomp (c⁻¹ • Y) (by simp [hy])
    have b := hb _ m _ hs
    rw [mul_sub, sub_mul] at b
    simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, smul_comm c s] using b
  have allB (X Y : M) (hx : X.trace = 0) (hy : Y.trace = 0) : X*Y-Y*X ∈ H := by
    by_cases h : X ∈ H
    · have h1 : X + Z ∉ H := fun e => nZ (by simpa using H.sub_mem e h)
      have t := H.sub_mem (outside (X+Z) Y (K.add_mem (incl h) hZ) h1 hy)
        (outside Z Y hZ nZ hy)
      rw [add_mul, mul_add] at t
      convert t using 1
      abel
    exact outside X Y hx h hy
  apply miss
  intro X hx
  change X.trace = 0 at hx
  simp [trace, Fin.sum_univ_two] at hx
  have a := allB !![0,X 0 0;0,0] !![0,0;1,0] (by simp [trace, Fin.sum_univ_two])
    (by simp [trace, Fin.sum_univ_two])
  have b := allB !![1,0;0,-1] !![0,X 0 1 / 2; -X 1 0 / 2,0]
    (by simp [trace, Fin.sum_univ_two]) (by simp [trace, Fin.sum_univ_two])
  convert H.add_mem a b using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eq_neg_of_add_eq_zero_left hx] <;> ring
