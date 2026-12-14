import OMAStatements.S_mo_319770
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_319770.main := by
  have conj (n : ℕ) (A : specialUnitaryGroup (Fin n) ℂ) :
      A.val.map (starRingEnd ℂ) ∈ specialUnitaryGroup (Fin n) ℂ := by
    obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp A.property
    apply mem_specialUnitaryGroup_iff.mpr
    refine ⟨map_star_mem_unitaryGroup_iff.mpr hu,?_⟩
    change ((starRingEnd ℂ).mapMatrix A.val).det = 1
    rw [← RingHom.map_det,hd,map_one]
  constructor
  · intro n
    let f (A : specialUnitaryGroup (Fin n) ℂ) : specialUnitaryGroup (Fin n) ℂ :=
      ⟨_,conj n A⟩
    have inv (A) : f (f A) = A := by
      apply Subtype.ext
      ext i j
      exact star_star _
    let φ : MulAut (specialUnitaryGroup (Fin n) ℂ) :=
      { toFun := f
        invFun := f
        left_inv := inv
        right_inv := inv
        map_mul' := fun A B => Subtype.ext ((starRingEnd ℂ).mapMatrix.map_mul A.val B.val) }
    exact ⟨φ, fun A => rfl,inv⟩
  · let j : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1;1,0]
    have hj : j ∈ specialUnitaryGroup (Fin 2) ℂ := by
      rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
      constructor
      · ext i k
        fin_cases i <;> fin_cases k <;>
          norm_num [j, star_eq_conjTranspose, mul_apply, Fin.sum_univ_two, one_apply]
      · norm_num [j,det_fin_two]
    let J : specialUnitaryGroup (Fin 2) ℂ := ⟨j,hj⟩
    refine ⟨J, fun A => ?_⟩
    obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp A.property
    have adj : star A.val = A.val.adjugate := by
      have u := mem_unitaryGroup_iff.mp hu
      calc
        _ = (A.val.adjugate * A.val) * star A.val := by rw [adjugate_mul,hd,one_smul,one_mul]
        _ = _ := by rw [mul_assoc,u,mul_one]
    let B : specialUnitaryGroup (Fin 2) ℂ := ⟨_,conj 2 A⟩
    suffices J * A * J⁻¹ = B by exact congrArg Subtype.val this
    apply mul_inv_eq_iff_eq_mul.mpr
    apply Subtype.ext
    change j * A.val = (star A.val).transpose * j
    rw [adj,adjugate_fin_two]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [j,mul_apply,Fin.sum_univ_two]
