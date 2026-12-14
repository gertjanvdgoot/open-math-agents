import OMAStatements.S_mo_403457
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Matrix

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_403457.main := by
  constructor
  · intro A B
    obtain ⟨a,b,_⟩ := mem_specialOrthogonalGroup_fin_two_iff.mp A.property
    obtain ⟨c,d,_⟩ := mem_specialOrthogonalGroup_fin_two_iff.mp B.property
    apply Subtype.ext
    change A.val * B.val = B.val * A.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, a,b,c,d] <;> ring
  · have pick {α : Type} (x y z : α) : ![x,y,z] 2 = z := rfl
    have pick2 {α : Type} (x : α) (v : Fin 2 → α) : vecCons x v 2 = v 1 := rfl
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,0; 0,0,1; 1,0,0]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![-1,0,0; 0,-1,0; 0,0,1]
    have ha : A ∈ specialOrthogonalGroup (Fin 3) ℝ := by
      rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [A,mul_apply,Fin.sum_univ_three,one_apply, pick, pick2]
      · norm_num [A, det_fin_three, pick, pick2]
    have hb : B ∈ specialOrthogonalGroup (Fin 3) ℝ := by
      rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [B,mul_apply,Fin.sum_univ_three,one_apply, pick, pick2]
      · norm_num [B, det_fin_three, pick, pick2]
    refine ⟨⟨A,ha⟩, ⟨B,hb⟩, fun h => ?_⟩
    have e : (A * B) 1 2 = (B * A) 1 2 := congrArg (fun M => M 1 2) (congrArg Subtype.val h)
    norm_num [A,B,mul_apply, Fin.sum_univ_three, pick, pick2] at e
