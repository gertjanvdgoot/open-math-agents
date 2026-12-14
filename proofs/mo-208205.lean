import OMAStatements.S_mo_208205
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.GroupWithZero.Action.Basic

theorem OMA.solution : type_of% @OMA.S_mo_208205.main := by
  classical
  intro G L _ _ _ _ r b
  let P := G × Fin r → ℤ
  let e := Pi.basisFun ℤ (G × Fin r)
  let a (g : G) : P →ₗ[ℤ] P := e.constr ℤ (fun p => e (g*p.1,p.2))
  have ae (g : G) (p : G × Fin r) : a g (e p) = e (g*p.1,p.2) := e.constr_basis _ _ _
  have one : a 1 = LinearMap.id := by
    apply e.ext
    intro i
    simp [ae]
  have mul (g h : G) : a (g*h) = (a g).comp (a h) := by
    apply e.ext
    intro i
    simp [ae,mul_assoc]
  let inst : DistribMulAction G P :=
    { smul := fun g x => a g x
      one_smul := fun x => LinearMap.congr_fun one x
      mul_smul := fun g h x => LinearMap.congr_fun (mul g h) x
      smul_zero := fun g => map_zero (a g)
      smul_add := fun g => map_add (a g) }
  let φ : P →ₗ[ℤ] L := e.constr ℤ (fun p => p.1 • b p.2)
  have pe (p : G × Fin r) : φ (e p) = p.1 • b p.2 := e.constr_basis _ _ _
  refine ⟨P, inferInstance, inst, e, φ, ae, ?_, ?_⟩
  · intro g x
    let l := (DistribMulAction.toAddEquiv L g).toAddMonoidHom.toIntLinearMap
    have eq : φ.comp (a g) = l.comp φ := by
      apply e.ext
      intro i
      rw [LinearMap.comp_apply, ae, pe, LinearMap.comp_apply, pe]
      exact mul_smul g i.1 (b i.2)
    exact LinearMap.congr_fun eq x
  · intro y
    refine ⟨∑ i, b.repr y i • e (1,i), ?_⟩
    simp only [map_sum, map_smul, pe, one_smul]
    exact b.sum_repr y
