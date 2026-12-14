import OMAStatements.S_mo_278429

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_278429.main := by
  constructor
  · intro M N L _ _ _
    let a (f : (M ⊗[ℕ] N) →+ L) : M →+ N →+ L :=
      { toFun := fun m =>
          { toFun := fun n => f (m ⊗ₜ[ℕ] n)
            map_zero' := by simp
            map_add' := by intros; simp [tmul_add] }
        map_zero' := by ext; simp
        map_add' := by intros; ext; simp [add_tmul] }
    let b (g : M →+ N →+ L) : (M ⊗[ℕ] N) →+ L :=
      liftAddHom g (by intro r m n; simp [map_nsmul])
    refine ⟨⟨a,b,?_,?_⟩,fun _ _ _ => rfl⟩
    · intro f
      ext z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul m n => rfl
      | add x y hx hy => rw [map_add,map_add,hx,hy]
    · intro g; ext; rfl
  · intro M N _ _
    exact ⟨(equivOfCompatibleSMul ℤ ℕ ℕ M N).toAddEquiv, fun m n => rfl⟩
