import OMAStatements.S_mo_477681
import Mathlib.Algebra.Group.Subgroup.Ker

theorem OMA.solution : type_of% @OMA.S_mo_477681.main := by
  intro F _ n
  let f : Matrix.GeneralLinearGroup (Fin n) F →* ℝ :=
    { toFun := fun g => ‖g.val.det‖
      map_one' := by change ‖(1 : Matrix (Fin n) (Fin n) F).det‖ = 1; simp
      map_mul' := fun g h => by rw [Units.val_mul, Matrix.det_mul, norm_mul] }
  exact ⟨f.ker, inferInstance, fun _ => Iff.rfl⟩
