import OMAStatements.S_mo_324409

open alternatingGroup

theorem OMA.solution : type_of% @OMA.S_mo_324409.main := by
  have nc (n : ℕ) (hn : 3 < n) :
      ∃ g h : alternatingGroup (Fin n), g*h ≠ h*g := by
    by_contra! h
    have := isMulCommutative_iff_card_le_three.mp (IsMulCommutative.of_comm h)
    simpa [not_le.mpr hn] using this
  refine ⟨alternatingGroup.isSimpleGroup (by simp), nc 6 (by decide),
    alternatingGroup.isSimpleGroup (by simp), nc 5 (by decide), ?_⟩
  let s : Finset (Fin 6) := Finset.univ.erase 0
  have eq : MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) =
      (alternatingGroup.ofSubtype s).range := by
    ext g
    rw [MulAction.mem_stabilizer_iff, mem_range_ofSubtype_iff]
    change g.val 0 = 0 ↔ _
    constructor
    · intro h i hi
      have ne : i ≠ 0 := by
        intro e
        subst i
        exact (Equiv.Perm.mem_support.mp hi) h
      simp [s,ne]
    · intro sub
      by_contra h
      have := sub (Equiv.Perm.mem_support.mpr h)
      simp [s] at this
  let e : s ≃ Fin 5 := Fintype.equivOfCardEq (by simp [s,Finset.card_erase_of_mem])
  exact ⟨((MulEquiv.subgroupCongr eq).trans
    (MonoidHom.ofInjective alternatingGroup.ofSubtype_injective).symm).trans e.altCongrHom⟩
