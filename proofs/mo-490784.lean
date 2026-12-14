import OMAStatements.S_mo_490784
import Mathlib.Algebra.Colimit.DirectLimit

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_490784.main := by
  intro F _ φ hφ hc
  let A := fun _ : ℕ => F
  let f (i j : ℕ) (_ : i ≤ j) : A i →* A j :=
    { toFun := φ^[j-i]
      map_one' := iterate_map_one φ _
      map_mul' := iterate_map_mul φ _ }
  let : DirectedSystem A (f · · ·) := by
    constructor
    · intro i x
      change φ^[i-i] x = x
      rw [Nat.sub_self]; rfl
    · intro k j i hij hjk x
      change φ^[k-j] (φ^[j-i] x) = φ^[k-i] x
      rw [← Function.iterate_add_apply, show k-j+(j-i) = k-i by omega]
  let G := DirectLimit A f
  let ι (n : ℕ) : F →* G :=
    { toFun := fun x => ⟦⟨n,x⟩⟧
      map_one' := (DirectLimit.one_def n).symm
      map_mul' := fun x y => (DirectLimit.mul_def (G := A) (f := f) n x y).symm }
  have step (n : ℕ) (x : F) : ι (n+1) (φ x) = ι n x := by
    have e : f n (n+1) (by omega) x = φ x := by
      change φ^[n+1-n] x = φ x
      rw [show n+1-n = 1 by omega]; rfl
    rw [← e]
    exact (DirectLimit.eq_of_le (f := f) (F := A) ⟨n,x⟩ (n+1) (Nat.le_succ n)).symm
  have sur (g : G) : ∃ n x, ι n x = g := by
    obtain ⟨n,x,e⟩ := DirectLimit.exists_eq_mk f g
    exact ⟨n,x,e.symm⟩
  have inj (n : ℕ) : Function.Injective (ι n) :=
    DirectLimit.mk_injective f (fun i j _ => hφ.iterate (j-i)) n
  refine ⟨G, inferInstance, ι, step, sur, inj, ?_, fun h => (inj 0).nontrivial⟩
  apply top_unique
  intro g _
  obtain ⟨n,x,rfl⟩ := sur g
  rw [← step]
  have h : (commutator F).map (ι (n+1)) ≤ commutator G := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact h ⟨_,hc x,rfl⟩
