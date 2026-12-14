import OMAStatements.S_mo_280625

theorem OMA.solution : type_of% @OMA.S_mo_280625.main := by
  intro G F _ _ n ρ
  refine ⟨Subalgebra.centralizer F (Set.range fun g => (ρ g).val), ?_⟩
  ext x
  simp [Set.centralizer]
