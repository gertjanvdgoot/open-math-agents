import OMAStatements.S_mo_240336
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Matrix

namespace CycleFive

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℂ

set_option maxHeartbeats 1500000 in
lemma fifth (A : M) :
    A^5 = (A.trace^4 - 3*A.trace^2*A.det + A.det^2) • A +
      Matrix.scalar (Fin 2) (2*A.trace*A.det^2 - A.trace^3*A.det) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, mul_apply, Fin.sum_univ_two, trace, det_fin_two, scalar_apply] <;> ring

lemma coeff (t d c : ℂ) (hd : d ≠ 0) (ht : c*t = t^2-2*d) (he : c^2*d = d^2) :
    t^4-3*t^2*d+d^2 ≠ 0 := by
  have hc : c^2 = d := mul_right_cancel₀ hd (by rw [he, sq])
  have h : (t^2-d)*(t^2-4*d) = 0 := by
    linear_combination t^2 * hc - (c*t + (t^2-2*d)) * ht
  intro hz
  rcases mul_eq_zero.mp h with h|h
  · apply pow_ne_zero 2 hd
    linear_combination (t^2-2*d)*h - hz
  · apply pow_ne_zero 2 hd
    linear_combination (hz - (t^2+d)*h) / 5

lemma scalar_of_fifth (A : M) (z : ℂ) (hz : A^5 = scalar (Fin 2) z)
    (h : A.trace^4 - 3*A.trace^2*A.det + A.det^2 ≠ 0) :
    A ∈ Set.range (scalar (Fin 2)) := by
  let k := A.trace^4 - 3*A.trace^2*A.det + A.det^2
  let w := 2*A.trace*A.det^2 - A.trace^3*A.det
  rw [fifth] at hz
  have eq : k • A = scalar (Fin 2) (z-w) := by
    rw [map_sub]
    exact eq_sub_of_add_eq hz
  refine ⟨k⁻¹*(z-w), ?_⟩
  calc
    _ = k⁻¹ • scalar (Fin 2) (z-w) := by
      ext i j; simp [scalar_apply, diagonal_apply]
    _ = A := by rw [← eq, inv_smul_smul₀ h]

end CycleFive

open CycleFive

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240336.main) := by
  rintro ⟨φ,inj⟩
  let x : Equiv.Perm (Fin 5) :=
    { toFun := fun i => i + 1
      invFun := fun i => i + 4
      left_inv := by decide
      right_inv := by decide }
  let y : Equiv.Perm (Fin 5) :=
    { toFun := fun i => 2*i
      invFun := fun i => 3*i
      left_inv := by decide
      right_inv := by decide }
  have hx : x^5 = 1 := by apply Equiv.ext; intro i; fin_cases i <;> rfl
  have hy : y*x*y⁻¹ = x^2 := by
    apply Equiv.ext
    change ∀ i : Fin 5, 2 * (3 * i + 1) = i + 1 + 1
    decide
  let q := QuotientGroup.mk' (Subgroup.center G)
  obtain ⟨A,ha⟩ := (show Function.Surjective q from QuotientGroup.mk_surjective) (φ x)
  obtain ⟨B,hb⟩ := (show Function.Surjective q from QuotientGroup.mk_surjective) (φ y)
  have he : q (B*A*B⁻¹) = q (A^2) := by
    rw [map_mul, map_mul, map_inv, map_pow, ha, hb, ← map_inv, ← map_mul, ← map_mul, hy, map_pow]
  obtain ⟨C,hC,e⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center G)).mp he
  obtain ⟨c,hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hC
  have eq : c • (B.val*A.val*(B⁻¹).val) = A.val^2 := by
    rw [Subgroup.mem_center_iff.mp hC (B*A*B⁻¹)] at e
    rw [smul_eq_diagonal_mul, ← scalar_apply, hc]
    exact congrArg Units.val e
  have ht := congrArg Matrix.trace eq
  have hd := congrArg Matrix.det eq
  have ts : (A.val^2).trace = A.val.trace^2-2*A.val.det := by
    simp [sq, trace, Fin.sum_univ_two, mul_apply, det_fin_two]; ring
  rw [trace_smul, trace_units_conj, smul_eq_mul, ts] at ht
  rw [det_smul, det_units_conj, Fintype.card_fin, det_pow] at hd
  have h5 : A^5 ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (A^5) = 1
    rw [map_pow, ha, ← map_pow, hx, map_one]
  obtain ⟨z,hz⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp h5
  have hA : A ∈ Subgroup.center G := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    (scalar_of_fifth A.val z hz.symm (coeff _ _ c A.det_ne_zero ht hd))
  have h1 : q A = 1 := (QuotientGroup.eq_one_iff A).mpr hA
  have h0 : x = 1 := inj (by rw [← ha, h1, map_one])
  exact (by decide : (1 : Fin 5) ≠ 0) (congrArg (fun p : Equiv.Perm (Fin 5) => p 0) h0)
