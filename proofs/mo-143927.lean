import OMAStatements.S_mo_143927
import Mathlib.Tactic.Linarith

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143927.main) := by
  intro h
  obtain ⟨a,e⟩ := h 1 le_rfl ((X 0 : MvPolynomial (Fin 1) ℤ) ^ 2)
    ⟨fun _ _ => 1, by simp [sq]⟩
  have t := congrArg (eval (fun _ : Fin 1 => (1 : ℤ))) e
  simp at t
  nlinarith [sq_nonneg (a 0)]
