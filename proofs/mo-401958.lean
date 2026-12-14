import OMAStatements.S_mo_401958
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_401958.main := by
  intro A _ hu
  let P := fun x : A => ∃ C : ℝ, ∀ n : ℕ, ‖x ^ n‖ ≤ C
  have prod {x y : A} {C D : ℝ} (hx : ∀ i : ℕ, ‖x ^ i‖ ≤ C)
      (hy : ∀ j : ℕ, ‖y ^ j‖ ≤ D) (i j : ℕ) : ‖x^i * y^j‖ ≤ C * D :=
    (norm_mul_le _ _).trans (mul_le_mul (hx i) (hy j) (norm_nonneg _) ((norm_nonneg _).trans (hx i)))
  have add {x y : A} (a : P x) (b : P y) : P (x+y) := by
    obtain ⟨C,hx⟩ := a
    obtain ⟨D,hy⟩ := b
    have aux (n i j : ℕ) : ‖x^i * y^j * (x+y)^n‖ ≤ C*D := by
      induction n generalizing i j with
      | zero => simpa using prod hx hy i j
      | succ n ih =>
        rw [show x^i * y^j * (x+y)^(n+1) =
            x^(i+1) * y^j * (x+y)^n + x^i * y^(j+1) * (x+y)^n by ring]
        exact (hu _ _).trans (max_le (ih _ _) (ih _ _))
    exact ⟨C*D, fun n => by simpa using aux n 0 0⟩
  let S : Subring A :=
    { carrier := {x | P x}
      one_mem' := ⟨‖(1 : A)‖, fun n => by simp⟩
      zero_mem' := ⟨‖(1 : A)‖, fun n => by cases n <;> simp⟩
      add_mem' := fun a b => add a b
      neg_mem' := by
        rintro x ⟨C,hx⟩
        exact ⟨C, fun n => by
          rcases Nat.even_or_odd n with h|h
          · rw [h.neg_pow]; exact hx n
          · rw [h.neg_pow, norm_neg]; exact hx n⟩
      mul_mem' := by
        rintro x y ⟨C,hx⟩ ⟨D,hy⟩
        exact ⟨C*D, fun n => by rw [mul_pow]; exact prod hx hy n n⟩ }
  exact ⟨S, rfl⟩
