import OMAStatements.S_mo_309597
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi

theorem OMA.solution : type_of% @OMA.S_mo_309597.main := by
  intro m k _ _ c a ha
  let f (n : ℕ) (i : Fin k) := a (n + i.val)
  obtain ⟨x,y,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨u,v,lt,e⟩ : ∃ u v, u < v ∧ f u = f v := by
    rcases lt_or_gt_of_ne hne with l|l
    · exact ⟨x,y,l,he⟩
    · exact ⟨y,x,l,he.symm⟩
  refine ⟨u,v-u,by omega,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n < u+k
    · have eq : a (u+(n-u)) = a (v+(n-u)) := congrFun e ⟨n-u,by omega⟩
      rw [show u+(n-u) = n by omega, show v+(n-u) = n+(v-u) by omega] at eq
      exact eq.symm
    rw [show n+(v-u) = (n-k+(v-u))+k by omega, ha,
        show a n = a (n-k+k) by rw [Nat.sub_add_cancel (by omega : k ≤ n)], ha (n-k)]
    apply Finset.sum_congr rfl
    intro i _
    rw [show n-k+(v-u)+i.val = n-k+i.val+(v-u) by omega, ih _ (by omega) (by omega)]
