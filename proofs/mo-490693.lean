import OMAStatements.S_mo_490693
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_490693.main := by
  intro n X ht hn
  constructor
  · intro h
    obtain ⟨a,b,hab⟩ : ∃ a b, X a b ≠ 0 := by
      by_contra! hz
      exact hn (Matrix.ext fun i j => hz i j)
    have ba := lt_of_not_ge (fun h => hab (ht a b h))
    refine ⟨a,b,ba,hab,?_⟩
    intro i j ne
    by_contra hne
    have ji := lt_of_not_ge (fun h => hne (ht i j h))
    have test (r : Fin n) (hr : r = a ∨ r = b) : i = r ∨ j = r := by
      by_contra! no
      let d (s : Fin n) : ℂ := if s = r then -1 else 1
      obtain ⟨l,e⟩ := h d (by intro s; unfold d; split <;> norm_num)
      have val (u v : Fin n) (hu : X u v ≠ 0) : d u * (d v)⁻¹ = l := by
        apply mul_right_cancel₀ hu
        have eq := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A u v) e
        simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at eq
        rw [← eq]
        ring
      have t := (val a b hab).trans (val i j hne).symm
      rcases hr with rfl|rfl <;> norm_num [d,no.1,no.2,ba.ne,ba.ne'] at t
    have t1 := test a (.inl rfl)
    have t2 := test b (.inr rfl)
    omega
  · rintro ⟨a,b,_,_,hs⟩ d _
    refine ⟨d a * (d b)⁻¹, ?_⟩
    ext i j
    simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i ≠ a ∨ j ≠ b
    · simp [hs i j h]
    push Not at h
    rw [h.1,h.2]
    ring
