import OMAStatements.S_mo_375573
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

open Matrix

namespace LastRow

def cond (p : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) := p ∣ M 2 0 ∧ p ∣ M 2 1

variable {p : ℤ} {A B : Matrix (Fin 3) (Fin 3) ℤ}

lemma mul (a : cond p A) (b : cond p B) : cond p (A * B) := by
  unfold cond
  simp only [mul_apply, Fin.sum_univ_three]
  exact ⟨dvd_add (dvd_add (dvd_mul_of_dvd_left a.1 _) (dvd_mul_of_dvd_left a.2 _))
    (dvd_mul_of_dvd_right b.1 _), dvd_add (dvd_add (dvd_mul_of_dvd_left a.1 _)
    (dvd_mul_of_dvd_left a.2 _)) (dvd_mul_of_dvd_right b.2 _)⟩

lemma inv (a : cond p A) (h : A * B = 1) : cond p B := by
  have aux (i : Fin 3) : p ∣ (1 : Matrix (Fin 3) (Fin 3) ℤ) 2 i - A 2 2 * B 2 i := by
    rw [← h, mul_apply, Fin.sum_univ_three, add_sub_cancel_right]
    exact dvd_add (dvd_mul_of_dvd_left a.1 _) (dvd_mul_of_dvd_left a.2 _)
  have e := aux 2
  simp only [one_apply_eq] at e
  have f (i : Fin 3) (hi : 2 ≠ i) : p ∣ B 2 i := by
    have d := aux i
    rw [one_apply_ne hi] at d
    have key : B 2 i = (1 - A 2 2 * B 2 2) * B 2 i - (0 - A 2 2 * B 2 i) * B 2 2 := by ring
    rw [key]
    exact dvd_sub (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left d _)
  exact ⟨f 0 (by decide), f 1 (by decide)⟩

end LastRow

theorem OMA.solution : type_of% @OMA.S_mo_375573.main := by
  intro N hN
  letI : NeZero N := ⟨by omega⟩
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
    { carrier := {g | LastRow.cond N g.val}
      one_mem' := by
        change LastRow.cond N 1
        simp [LastRow.cond, Matrix.one_apply]
      mul_mem' := fun {a b} ha hb => LastRow.mul (A := a.val) (B := b.val) ha hb
      inv_mem' := fun {a} ha => LastRow.inv (A := a.val) (B := (a⁻¹).val) ha
        (congrArg Subtype.val (mul_inv_cancel a)) }
  refine ⟨H, fun _ => Iff.rfl, ?_⟩
  let f : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) (ZMod N) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  apply Subgroup.finiteIndex_of_le (H := f.ker)
  intro M hM
  have e : f M = 1 := hM
  have e' : M.val.map (Int.castRingHom (ZMod N)) = 1 := congrArg Subtype.val e
  have aux (i : Fin 3) (hi : 2 ≠ i) : (N : ℤ) ∣ M.val 2 i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hi' := congrArg (fun X : Matrix (Fin 3) (Fin 3) (ZMod N) => X 2 i) e'
    simpa [Matrix.one_apply, hi] using hi'
  exact ⟨aux 0 (by decide), aux 1 (by decide)⟩
