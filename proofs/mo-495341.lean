import OMAStatements.S_mo_495341
import Mathlib.Algebra.Polynomial.Coeff

open OMA.S_mo_495341

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495341.main) := by
  rintro ⟨k,_,h⟩
  have zero (u : GlobalSections k (-1)) : u.val = (0,0) := by
    apply Prod.ext
    · apply Polynomial.ext
      intro i
      have e := u.property ((i : ℤ)+1)
      simpa [show ¬ (i : ℤ)+1 ≤ 0 by omega] using e
    · apply Polynomial.ext
      intro i
      have e := u.property (-(i : ℤ))
      simpa [show ¬ 0 ≤ -(i : ℤ)+ -1 by omega] using e.symm
  obtain ⟨u,v,ne⟩ := h (-1)
  exact ne (Subtype.ext ((zero u).trans (zero v).symm))
