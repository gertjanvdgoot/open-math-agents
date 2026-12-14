import OMAStatements.S_mo_323762

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323762.main) := by
  rintro ⟨W,_,_,x,d,A,_,w,h,hx,hd,hw⟩
  have h1 : (1 : W) ∈ A w := by
    rw [← h]
    apply AddSubgroup.sub_mem
    · simpa using SetLike.GradedMul.mul_mem hd hx
    · simpa using SetLike.GradedMul.mul_mem hx hd
  exact hw (DirectSum.degree_eq_of_mem_mem A h1 SetLike.GradedOne.one_mem one_ne_zero)
