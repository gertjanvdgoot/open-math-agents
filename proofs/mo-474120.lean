import OMAStatements.S_mo_474120

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_474120.main := by
  intro F _ _ _ f hf
  let p : F[X] := X ^ Fintype.card F - X
  let g := EuclideanDomain.gcd f p
  have gf : g ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have gp : g ∣ p := EuclideanDomain.gcd_dvd_right _ _
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hf gf
  have hp : p.Splits := by
    unfold p
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def,
      Finset.card_univ, FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  have hs := hp.of_dvd (FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card) gp
  have h : (∃ a : F, f.eval a = 0) ↔ ¬ IsUnit g := by
    rw [isUnit_iff_degree_eq_zero]
    constructor
    · rintro ⟨a,ha⟩
      have hd : X - C a ∣ g := EuclideanDomain.dvd_gcd
        (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr (by simp [IsRoot,p,FiniteField.pow_card]))
      have l := natDegree_le_of_dvd hd hg
      rw [natDegree_X_sub_C] at l
      exact (natDegree_pos_iff_degree_pos.mp l).ne'
    · intro h
      obtain ⟨a,ha⟩ := hs.exists_eval_eq_zero h
      exact ⟨a,dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr ha) gf)⟩
  refine ⟨h.trans ?_,h⟩
  change ¬ IsUnit g ↔ 0 < g.natDegree
  rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hg]
  simp [Nat.pos_iff_ne_zero]
