import OMAStatements.S_mo_279253
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Algebra.Basic

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  intro k B G _ _ _ _ _ _ _ h
  let c : k := (Fintype.card G : k)⁻¹
  let R (x : B) := c • ∑ g : G, g • x
  have inv (x : B) (g : G) : g • R x = R x := by
    unfold R
    rw [smul_comm g c, Finset.smul_sum]
    simp_rw [← mul_smul]
    exact congrArg (c • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun u : G => u • x))
  have fix (x : B) (hx : ∀ g : G, g • x = x) : R x = x := by
    simp only [R,hx,sum_const,card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, show c * (Fintype.card G : k) = 1 from inv_mul_cancel₀ h, one_smul]
  have add (x y : B) : R (x+y) = R x + R y := by
    simp [R,smul_add,Finset.sum_add_distrib]
  have mul (a x : B) (ha : ∀ g : G, g • a = a) : R (a*x) = a * R x := by
    simp only [R,smul_mul',ha,← Finset.mul_sum,mul_smul_comm]
  exact ⟨R,inv,fix,add,mul⟩
