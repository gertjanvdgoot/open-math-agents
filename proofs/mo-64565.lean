import OMAStatements.S_mo_64565
import Mathlib.Algebra.Ring.Int.Defs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64565.main) := by
  intro h
  let S (i x : ℕ) : AddSubgroup ℤ := if x ≤ i then ⊤ else ⊥
  have mono (i j : ℕ) (hij : i ≤ j) (x : ℕ) : S i x ≤ S j x := by
    by_cases h : x ≤ i
    · simp [S,h,h.trans hij]
    · simp [S,h]
  have cover (x : ℕ) (a : ℤ) : ∃ i, a ∈ S i x := ⟨x, by simp [S]⟩
  obtain ⟨i,hi⟩ := h ℕ (fun _ => ℤ) S mono cover (fun _ => 1)
  have := hi (i+1)
  rw [show S i (i+1) = ⊥ from if_neg (by omega), AddSubgroup.mem_bot] at this
  exact (by decide : (1 : ℤ) ≠ 0) this
