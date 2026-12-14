import OMAStatements.S_mo_365136

open MonoidAlgebra MulOpposite

theorem OMA.solution : type_of% @OMA.S_mo_365136.main := by
  intro k G _ _
  let f : G →* (MonoidAlgebra k G)ᵐᵒᵖ :=
    { toFun := fun g => op (single g⁻¹ 1)
      map_one' := by simp; rfl
      map_mul' := by intro g h; simp [← op_mul, single_mul_single] }
  let L := lift k (MonoidAlgebra k G)ᵐᵒᵖ G f
  have hs (g : G) (c : k) : L (single g c) = op (single g⁻¹ c) := by
    rw [show L = lift k _ G f from rfl, lift_single]
    change c • op (single g⁻¹ (1 : k)) = _
    rw [← op_smul, smul_single, smul_eq_mul, mul_one]
  have hi (x : MonoidAlgebra k G) : unop (L (unop (L x))) = x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y ih jh => simp [ih,jh]
    | single g c => simp [hs]
  let e : MonoidAlgebra k G ≃ₐ[k] (MonoidAlgebra k G)ᵐᵒᵖ :=
    { L with
      invFun := fun y => unop (L (unop y))
      left_inv := hi
      right_inv := fun y => unop_injective (hi (unop y)) }
  exact ⟨e,hs,hi⟩
