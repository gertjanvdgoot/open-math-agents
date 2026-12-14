import OMAStatements.S_mo_270281
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open Matrix Finset Equiv

namespace RectDet

variable {k n : ℕ}

lemma sign_sq (σ : Perm (Fin k)) :
    ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

lemma expand (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A*B).det = ∑ f : Fin k → Fin n, (A.submatrix id f).det * ∏ i, B (f i) i := by
  simp only [det_apply', mul_apply, prod_univ_sum, Fintype.piFinset_univ,
    submatrix_apply, id_eq, prod_mul_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [sum_comm]

lemma formula (A B : Matrix (Fin k) (Fin n) ℝ) :
    (∑ f : Fin k → Fin n, (A.submatrix id f).det * (B.submatrix id f).det) =
    ∑ _σ : Perm (Fin k), (A * B.transpose).det := by
  have aux (σ : Perm (Fin k)) :
      (A * B.transpose).det =
        ∑ f : Fin k → Fin n, (A.submatrix id f).det *
          (((Perm.sign σ : ℤ) : ℝ) * ∏ i, B (σ i) (f i)) := by
    have e : (A * B.transpose).submatrix id σ = A * B.transpose.submatrix id σ := by
      ext i j; simp [mul_apply]
    have h := det_permute' σ (A * B.transpose)
    rw [e,expand] at h
    calc
      _ = ((Perm.sign σ : ℤ) : ℝ) * (((Perm.sign σ : ℤ) : ℝ) * (A * B.transpose).det) := by
        rw [← mul_assoc, sign_sq, one_mul]
      _ = _ := by
        rw [← h, Finset.mul_sum]
        apply sum_congr rfl
        intro f _
        simp only [submatrix_apply, id_eq, transpose_apply]
        ring
  simp_rw [fun f : Fin k → Fin n => det_apply' (B.submatrix id f), Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => (aux σ).symm

lemma rearrange (f : Fin k → Fin n) (hf : Function.Injective f) :
    ∃ (I : Fin k ↪o Fin n) (σ : Perm (Fin k)), ∀ i, I (σ i) = f i := by
  let s := univ.image f
  have hs : s.card = k := by simp [s,card_image_of_injective _ hf]
  let e := s.orderEmbOfFin hs
  have ex (i : Fin k) : ∃ j, e j = f i := by
    change f i ∈ Set.range (s.orderEmbOfFin hs)
    rw [range_orderEmbOfFin]
    simp [s]
  choose p hp using ex
  have inj : Function.Injective p := fun i j h => hf (by rw [← hp, ← hp j, h])
  exact ⟨e,Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),hp⟩

end RectDet

open RectDet

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_270281.main := by
  rintro k m n A Z ha ⟨I,hi⟩ hz J
  let B := Z.submatrix J id
  have hB (f : Fin k ↪o Fin n) : 0 < (B.submatrix id f).det := hz J f
  have nonneg (f : Fin k → Fin n) :
      0 ≤ (A.submatrix id f).det * (B.submatrix id f).det := by
    by_cases h : Function.Injective f
    · obtain ⟨t,σ,he⟩ := rearrange f h
      have eq (X : Matrix (Fin k) (Fin n) ℝ) :
          X.submatrix id f = (X.submatrix id t).submatrix id σ := by
        ext i j; simp [he]
      rw [eq A,eq B,det_permute',det_permute',mul_mul_mul_comm,sign_sq,one_mul]
      exact mul_nonneg (ha t) (hB t).le
    · unfold Function.Injective at h
      push Not at h
      obtain ⟨i,j,e,ne⟩ := h
      rw [det_zero_of_column_eq ne (by intro l; simp [e]), zero_mul]
  have pos : 0 < ∑ f : Fin k → Fin n, (A.submatrix id f).det * (B.submatrix id f).det :=
    sum_pos' (fun f _ => nonneg f) ⟨I, mem_univ _, mul_pos hi (hB I)⟩
  rw [formula] at pos
  have e : (A * Z.transpose).submatrix id J = A * B.transpose := by
    ext i j; simp [mul_apply,B]
  rw [e]
  by_contra! h
  exact pos.not_ge (sum_nonpos fun _ _ => h)
