import OMAStatements.S_mo_373803
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_373803.main := by
  constructor
  · intro V _ _ _ _ T
    exact Module.End.exists_eigenvalue T
  · refine ⟨Matrix.toLin' !![0,-1;1,0], ?_⟩
    intro μ h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have e := hv.apply_eq_smul
    have a := congrFun e 0
    have b := congrFun e 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at a b
    have z : (μ^2 + 1) * v 1 = 0 := by
      rw [b] at a
      linarith
    have h1 := (mul_eq_zero.mp z).resolve_left (by nlinarith [sq_nonneg μ])
    apply hv.2
    funext i
    fin_cases i <;> simp [b,h1]
