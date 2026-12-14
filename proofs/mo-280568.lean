import OMAStatements.S_mo_280568
import Mathlib.RingTheory.Ideal.Operations

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_280568.main := by
  intro R _ I n
  let M := Matrix (Fin (n+1)) (Fin (n+1)) R
  let i := Fin.last n
  let P (A : M) := ∀ j, A i j - (1 : M) i j ∈ I
  have aux (A B : M) (h : P A) (j : Fin (n+1)) : (A*B) i j - B i j ∈ I := by
    rw [← Matrix.sub_apply, show A*B-B = (A-1)*B by rw [sub_mul, one_mul], mul_apply]
    exact I.sum_mem fun k _ => I.mul_mem_right _ (h k)
  let H : Subgroup (Matrix.GeneralLinearGroup (Fin (n+1)) R) :=
    { carrier := {g | P g.val}
      one_mem' := fun j => by change (1 : M) i j - (1 : M) i j ∈ I; simp
      mul_mem' := fun {a b} ha hb j => by
        simpa using I.add_mem (aux a.val b.val ha j) (hb j)
      inv_mem' := fun {a} ha j => by
        have h := I.neg_mem (aux a.val a.inv ha j)
        rw [a.val_inv, neg_sub] at h
        exact h }
  exact ⟨H, fun _ => Iff.rfl⟩
