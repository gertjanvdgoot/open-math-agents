import OMAStatements.S_mo_68330

open OMA.S_mo_68330

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68330.main) := by
  intro h
  let G := Equiv.Perm (Fin 2)
  let M := Fin 2 → ℤ
  let ρ : Representation ℤ G M :=
    { toFun := fun g =>
        { toFun := fun x i => x (g⁻¹ i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by apply LinearMap.ext; intro x; rfl
      map_mul' := by intro a b; apply LinearMap.ext; intro x; rfl }
  obtain ⟨d,V,W,A,e,act⟩ := h G M ρ
  let g : G := Equiv.swap 0 1
  let x : M := fun i => if i = 0 then 1 else 0
  have t := act g x
  have left : ρ g x 0 = 0 := by
    change x ((Equiv.swap (0 : Fin 2) 1)⁻¹ 0) = 0
    simp [x]
  unfold orientationAction at t
  split at t
  · have eq := congrFun (e.injective t) 0
    rw [left] at eq
    simp [x] at eq
  · rw [← map_neg] at t
    have eq := congrFun (e.injective t) 0
    rw [left] at eq
    change (0 : ℤ) = -1 at eq
    exact (by decide : (0 : ℤ) ≠ -1) eq
