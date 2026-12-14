import OMAStatements.S_mo_196022
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic

open Matrix MvPolynomial Module

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_196022.main := by
  intro k K G _ _ _ _ _ n ρ σ
  rintro ⟨P,hP,h⟩
  let ι := Free.ChooseBasisIndex k K
  let b : Basis ι k K := Free.chooseBasis k K
  let L : K →ₗ[k] MvPolynomial ι k := b.constr k X
  let T := P.map L
  have E : (aeval b).toLinearMap.comp L = LinearMap.id := by
    apply b.ext
    intro i
    simp [L]
  have nonzero : T.det ≠ 0 := by
    intro hz
    have e : (aeval b).mapMatrix T = P := by
      ext i j
      exact LinearMap.congr_fun E (P i j)
    apply hP.ne_zero
    rw [← e, ← AlgHom.map_det, hz, map_zero]
  have ex : ∃ f : ι → k, eval f T.det ≠ 0 := by
    by_contra! h0
    exact nonzero (MvPolynomial.funext fun f => by rw [h0,map_zero])
  obtain ⟨f,hf⟩ := ex
  let l : K →ₗ[k] k := (aeval f).toLinearMap.comp L
  refine ⟨P.map l, isUnit_iff_ne_zero.mpr ?_, ?_⟩
  · rw [RingHom.map_det] at hf
    exact hf
  intro g
  ext i j
  have e := congrArg (fun A : Matrix (Fin n) (Fin n) K => l (A i j)) (h g)
  have left (r : k) (t : K) : l (algebraMap k K r * t) = r * l t := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have right (r : k) (t : K) : l (t * algebraMap k K r) = l t * r := by
    rw [mul_comm, left, mul_comm]
  simpa only [mul_apply, Matrix.map_apply, map_sum, left, right] using e
