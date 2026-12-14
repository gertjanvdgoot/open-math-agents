import OMAStatements.S_mo_454274
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : type_of% @OMA.S_mo_454274.main := by
  intro H _ S D fin nt le div
  obtain ⟨x,hx⟩ := exists_ne (0 : S)
  obtain ⟨y,_,hy⟩ := div x.val (le x.property) (Nat.card S) Nat.card_pos.ne'
  constructor
  · rintro ⟨r,hr⟩
    apply hx
    rw [← hr x, ← hy, map_nsmul]
    exact card_nsmul_eq_zero'
  · rintro ⟨K,hi,hs⟩
    have mem : y ∈ S ⊔ K := by rw [hs]; trivial
    obtain ⟨s,t,rfl⟩ := AddSubgroup.mem_sup'.mp mem
    rw [nsmul_add, ← AddSubgroup.coe_nsmul, card_nsmul_eq_zero', AddSubgroup.coe_zero, zero_add] at hy
    have z : x.val ∈ S ⊓ K := ⟨x.property, hy ▸ K.nsmul_mem t.property _⟩
    rw [hi, AddSubgroup.mem_bot] at z
    exact hx (Subtype.ext z)
