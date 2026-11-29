import OMAStatements.S_oeis_a205827
import Mathlib

namespace OMA.B2A205827

lemma root_pow (x : ℝ) (hx : 0 < x) (m : ℕ) (hm : 0 < m) : (x ^ ((1 : ℝ) / m)) ^ m = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  have : ((1 : ℝ) / m) * m = 1 := by field_simp
  rw [this, Real.rpow_one]

lemma core (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) (hk : 1 ≤ k) :
    (b / a) ^ k < a ↔ b ^ (1 / ((k : ℝ) + 1)) < a ^ (1 / (k : ℝ)) := by
  have hk0 : 0 < k := hk
  set u := b ^ (1 / ((k : ℝ) + 1)) with hu
  set v := a ^ (1 / (k : ℝ)) with hv
  have hu0 : 0 < u := Real.rpow_pos_of_pos hb _
  have hv0 : 0 < v := Real.rpow_pos_of_pos ha _
  have hu1 : u ^ (k + 1) = b := by
    have := root_pow b hb (k + 1) (by omega)
    simpa [hu] using this
  have hv1 : v ^ k = a := root_pow a ha k hk0
  have e1 : u < v ↔ u ^ (k * (k + 1)) < v ^ (k * (k + 1)) :=
    (pow_lt_pow_iff_left₀ hu0.le hv0.le (by positivity)).symm
  have e2 : u ^ (k * (k + 1)) = b ^ k := by
    rw [mul_comm, pow_mul, hu1]
  have e3 : v ^ (k * (k + 1)) = a ^ (k + 1) := by
    rw [pow_mul, hv1]
  rw [e1, e2, e3, div_pow, div_lt_iff₀ (pow_pos ha k), pow_succ]
  constructor <;> intro h <;> linarith

end OMA.B2A205827

theorem OMA.solution : type_of% @OMA.S_oeis_a205827.main := by
  have pos : ∀ k : ℕ, 0 < OMA.S_oeis_a205827.p k := fun k => by
    unfold OMA.S_oeis_a205827.p
    exact_mod_cast (Nat.prime_nth_prime (k - 1)).pos
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hk
  exact OMA.B2A205827.core _ _ (pos k) (pos (k + 1)) k hk
