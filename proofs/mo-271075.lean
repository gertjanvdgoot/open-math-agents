import OMAStatements.S_mo_271075
import Mathlib.Algebra.Polynomial.Coeff

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_271075.main := by
  intro k A _ _ _ F mono h1 hm
  let R : Subalgebra k A[X] :=
    { carrier := {p | ∀ n, p.coeff n ∈ F n}
      zero_mem' := fun n => by simp
      one_mem' := fun n => by
        rw [coeff_one]
        split
        · exact mono (Nat.zero_le n) h1
        · exact (F n).zero_mem
      add_mem' := fun hp hq n => by rw [coeff_add]; exact (F n).add_mem (hp n) (hq n)
      mul_mem' := by
        intro p q hp hq n
        rw [coeff_mul]
        apply Submodule.sum_mem
        intro ij hij
        have h := Finset.mem_antidiagonal.mp hij
        exact h ▸ hm _ _ _ (hp ij.1) _ (hq ij.2)
      algebraMap_mem' := by
        intro x n
        rw [Polynomial.algebraMap_apply, coeff_C]
        split
        · have e := (F 0).smul_mem x h1
          rw [Algebra.smul_def,mul_one] at e
          exact mono (Nat.zero_le n) e
        · exact (F n).zero_mem }
  refine ⟨R,fun _ => Iff.rfl,?_,?_⟩
  · intro n
    rw [coeff_X]
    split
    · exact mono (Nat.zero_le n) h1
    · exact (F n).zero_mem
  · intro n a ha
    refine ⟨monomial n a,?_,by simp⟩
    intro m
    rw [coeff_monomial]
    split
    · subst m; exact ha
    · exact (F m).zero_mem
