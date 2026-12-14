import OMAStatements.S_mo_429107

theorem OMA.solution : type_of% @OMA.S_mo_429107.main := by
  intro G B _ _ _ n
  let D : Subgroup G :=
    { carrier := {g | ∀ b : B, g • b ∈ n ↔ b ∈ n}
      one_mem' := fun b => by simp
      mul_mem' := fun {g h} hg hh b => by rw [mul_smul, hg, hh]
      inv_mem' := fun {g} hg b => by simpa using (hg (g⁻¹ • b)).symm }
  let S : Subring B :=
    { carrier := {b | ∀ g ∈ D, g • b = b}
      one_mem' := fun g _ => smul_one g
      zero_mem' := fun g _ => smul_zero g
      add_mem' := fun hx hy g h => by rw [smul_add, hx g h, hy g h]
      mul_mem' := fun hx hy g h => by rw [smul_mul', hx g h, hy g h]
      neg_mem' := fun hx g h => by rw [smul_neg, hx g h] }
  exact ⟨D,S,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
