import OMAStatements.S_mo_443018
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Lemmas

theorem OMA.solution : type_of% @OMA.S_mo_443018.main := by
  refine ⟨fun M _ => (multiplesHom M).symm.bijective, ?_, ?_, ?_, ?_⟩
  · intro G _
    constructor
    · intro f g h
      apply AddMonoidHom.ext_int
      simpa using DFunLike.congr_fun h 1
    · intro f
      refine ⟨zmultiplesHom G (f 1), AddMonoidHom.ext_nat ?_⟩
      simp
  · intro K _ f hf
    letI : CharZero K := ⟨by
      intro m n e
      have h : f (m : ℤ) = f (n : ℤ) := by simpa using e
      exact Int.ofNat_injective (hf h)⟩
    exact ⟨Rat.castHom K, RingHom.ext_int _ _, fun g _ => RingHom.ext_rat _ _⟩
  · intro n hn q
    refine ⟨q / n, ?_⟩
    rw [zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn : (n : ℚ) ≠ 0)]
  · rintro H ⟨q,hq,hn⟩
    refine ⟨q.num, Rat.num_ne_zero.mpr hn, ?_⟩
    have e := H.nsmul_mem hq q.den
    have eq := (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp q.num_div_den
    rw [nsmul_eq_mul, mul_comm, ← eq] at e
    exact e
