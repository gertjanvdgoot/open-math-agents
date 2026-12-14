import OMAStatements.S_mo_321774

open SimpleGraph Finset

theorem OMA.solution : type_of% @OMA.S_mo_321774.main := by
  intro V _ _ G _ hn h
  have aux (u v : V) (ne : u ≠ v) (na : ¬ G.Adj u v) :
      ∃ w, G.Adj u w ∧ G.Adj w v := by
    by_contra no
    have d : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      apply Finset.disjoint_left.mpr
      intro w hw hv
      exact no ⟨w,(G.mem_neighborFinset u w).mp hw, ((G.mem_neighborFinset v w).mp hv).symm⟩
    let s := G.neighborFinset u ∪ G.neighborFinset v
    have hu : u ∉ s := by simp [s,show ¬ G.Adj v u from fun e => na e.symm]
    have hv : v ∉ insert u s := by simp [s,na,ne.symm]
    have b := Finset.card_le_univ (insert v (insert u s))
    rw [card_insert_of_notMem hv,card_insert_of_notMem hu] at b
    have e : s.card = G.degree u + G.degree v := card_union_of_disjoint d
    have := h u v ne na
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨aux, ?_⟩
  constructor
  intro u v
  by_cases e : u = v
  · subst v; exact Reachable.refl _
  by_cases a : G.Adj u v
  · exact a.reachable
  obtain ⟨w,h1,h2⟩ := aux u v e a
  exact h1.reachable.trans h2.reachable
