import OMAStatements.S_mo_470315
import Mathlib.Algebra.GroupWithZero.Action.Basic

open AddMonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  let a (g : G) : M ≃+ M := DistribMulAction.toAddEquiv M g
  let φ : G →* (AddMonoidAlgebra k M ≃ₐ[k] AddMonoidAlgebra k M) :=
    { toFun := fun g => domCongr k k (a g)
      map_one' := by
        have h : a 1 = AddEquiv.refl M := by ext x; exact one_smul G x
        rw [h, domCongr_refl, AlgEquiv.aut_one]
      map_mul' := by
        intro g h
        have e : a (g*h) = (a h).trans (a g) := by ext x; exact mul_smul g h x
        rw [e, AlgEquiv.aut_mul, trans_domCongr_domCongr] }
  exact ⟨φ, fun g m r => domCongr_single (a g) m r⟩
