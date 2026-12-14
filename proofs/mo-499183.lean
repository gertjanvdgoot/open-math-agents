import OMAStatements.S_mo_499183

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_499183.main := by
  intro R _ r s
  let G := GeneralLinearGroup (Fin r) R × GeneralLinearGroup (Fin s) R
  let f : G →* Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
    { toFun := fun x => fromBlocks x.1.val 0 0 x.2.val
      map_one' := fromBlocks_one
      map_mul' := by intro x y; simp [fromBlocks_multiply]; exact ⟨rfl,rfl⟩ }
  let φ : G →* GeneralLinearGroup (Fin r ⊕ Fin s) R :=
    { toFun := fun x => ⟨f x, f x⁻¹, by rw [← map_mul,mul_inv_cancel,map_one],
          by rw [← map_mul,inv_mul_cancel,map_one]⟩
      map_one' := Units.ext (map_one f)
      map_mul' := fun x y => Units.ext (map_mul f x y) }
  refine ⟨φ, ?_, fun _ _ => rfl, fun A B => det_fromBlocks_zero₂₁ A.val 0 B.val⟩
  intro x y h
  have e : fromBlocks x.1.val 0 0 x.2.val = fromBlocks y.1.val 0 0 y.2.val :=
    congrArg Units.val h
  obtain ⟨a,_,_,b⟩ := fromBlocks_inj.mp e
  exact Prod.ext (Units.ext a) (Units.ext b)
