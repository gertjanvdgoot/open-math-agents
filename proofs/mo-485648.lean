import OMAStatements.S_mo_485648
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

theorem OMA.solution : type_of% @OMA.S_mo_485648.main := by
  have aux (P : Type) [PartialOrder P] (C A : Set P) (hc : IsChain (· ≤ ·) C)
      (ha : IsAntichain (· ≤ ·) A) : (C ∩ A).Subsingleton := by
    intro x hx y hy
    by_contra h
    exact h ((hc hx.1 hy.1 h).elim (ha.eq hx.2 hy.2) (ha.eq' hx.2 hy.2))
  refine ⟨aux,?_⟩
  intro P _ k C hc cov A ha
  choose f hf using cov
  have inj : Function.Injective (fun x : A => f x) := by
    intro x y he
    change f x.val = f y.val at he
    exact Subtype.ext (aux P (C (f y)) A (hc _) ha
      ⟨he ▸ hf x.val, x.property⟩ ⟨hf y.val,y.property⟩)
  simpa using Fintype.card_le_of_injective _ inj
