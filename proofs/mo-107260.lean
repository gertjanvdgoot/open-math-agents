import OMAStatements.S_mo_107260
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_107260.main := by
  intro F _ n hn
  let f : Fˣ →* GeneralLinearGroup (Fin n) F := GeneralLinearGroup.scalar (Fin n)
  have e (c : Fˣ) : (f c).val = (c : F) • (1 : Matrix (Fin n) (Fin n) F) := by
    rw [smul_eq_diagonal_mul, mul_one]
    rfl
  constructor
  · intro A
    rw [GeneralLinearGroup.center_eq_range_scalar]
    change (∃ c, f c = A) ↔ _
    exact ⟨fun ⟨c,h⟩ => ⟨c, by rw [← h, e]⟩,
      fun ⟨c,h⟩ => ⟨c, Units.ext ((e c).trans h.symm)⟩⟩
  · have inj : Function.Injective f := by
      intro c d h
      have t := congrArg Units.val h
      rw [e,e] at t
      let i : Fin n := ⟨0,hn⟩
      apply Units.ext
      simpa using congrArg (fun A : Matrix (Fin n) (Fin n) F => A i i) t
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨(MonoidHom.ofInjective inj).symm⟩
