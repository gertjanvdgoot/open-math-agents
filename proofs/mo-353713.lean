import OMAStatements.S_mo_353713
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_353713.main := by
  intro F _ n u v hu hv
  let a := LinearEquiv.toSpanNonzeroSingleton F _ u hu
  let b := LinearEquiv.toSpanNonzeroSingleton F _ v hv
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have he := hg (a 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at he
  have eq : g u = v := by simpa [a,b] using he.symm
  let f := LinearMap.GeneralLinearGroup.ofLinearEquiv g
  let M := Matrix.GeneralLinearGroup.toLin.symm f
  refine ⟨M, ?_⟩
  change (Matrix.GeneralLinearGroup.toLin M).val u = v
  rw [show Matrix.GeneralLinearGroup.toLin M = f from MulEquiv.apply_symm_apply _ _]
  exact eq
