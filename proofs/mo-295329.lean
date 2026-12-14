import OMAStatements.S_mo_295329
import Mathlib.GroupTheory.GroupAction.Blocks

open MulAction Finset
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_295329.main := by
  intro G Ω _ _ _ _ _ B ne h
  have aux (g : G) : (↑(B.image (g • ·)) : Set Ω) = g • (B : Set Ω) :=
    Finset.coe_image
  have b : IsBlock G (B : Set Ω) := by
    apply isBlock_iff_smul_eq_or_disjoint.mpr
    intro g
    rw [← aux]
    rcases h g with e|e
    · exact .inl (by rw [e])
    · exact .inr (Finset.disjoint_coe.mpr e)
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := ne
    obtain ⟨g,hg⟩ := exists_smul_eq G a x
    exact ⟨g,mem_image.mpr ⟨a,ha,hg⟩⟩
  · intro g k
    have e := b.smul_eq_smul_or_disjoint g k
    rw [← aux,← aux] at e
    exact e.imp (fun t => Finset.coe_injective t) (fun d => Finset.disjoint_coe.mp d)
  · intro g
    exact card_image_of_injective _ (MulAction.injective g)
  · simpa [Nat.card_eq_fintype_card] using b.ncard_dvd_card (Finset.coe_nonempty.mpr ne)
