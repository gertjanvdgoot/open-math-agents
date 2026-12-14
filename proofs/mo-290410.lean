import OMAStatements.S_mo_290410
import Mathlib.Data.ZMod.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290410.main) := by
  intro h
  let f : ℤ →+ ℤ := { toFun := fun x => 2*x, map_zero' := by simp,
                        map_add' := fun x y => mul_add _ _ _ }
  let g := (Int.castRingHom (ZMod 2)).toAddMonoidHom
  have inj : Function.Injective f := by
    intro x y he
    change 2*x = 2*y at he
    omega
  have exactness (b : ℤ) : g b = 0 ↔ ∃ a, f a = b := by
    change (b : ZMod 2) = 0 ↔ ∃ a, 2 * a = b
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [dvd_def, eq_comm]
  have tf (n : ℕ) (hn : n ≠ 0) (x : ℤ) (e : n • x = 0) : x = 0 := by
    rw [nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by omega)
  have he := h ℤ ℤ (ZMod 2) f g inj ZMod.intCast_surjective exactness tf tf 2 (by decide)
    1 (by decide)
  exact one_ne_zero he
