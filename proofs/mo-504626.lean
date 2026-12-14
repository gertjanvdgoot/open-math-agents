import OMAStatements.S_mo_504626
import Mathlib.Tactic.Linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504626.main) := by
  intro h
  obtain ⟨η,hη,eq⟩ := h 1 le_rfl (fun z => z 0) {0} 0 (continuous_apply _)
    isClosed_singleton rfl rfl 1 one_pos
  let t := min η 1 / 2
  have ht : 0 < t := half_pos (lt_min hη one_pos)
  have he : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  have lt : t < min η 1 := half_lt_self (lt_min hη one_pos)
  obtain ⟨ltη,lt1⟩ := lt_min_iff.mp lt
  have mem : (fun _ : Fin 1 => (t : ℂ)) ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    exact fun _ => he.trans_lt lt1
  obtain ⟨y,⟨_,hy⟩,e⟩ := (eq t (he.symm ▸ ht) (he.trans_lt ltη)).mp ⟨_,mem,rfl⟩
  change y = 0 at hy
  change y 0 = (t : ℂ) at e
  rw [hy,Pi.zero_apply] at e
  exact ht.ne' (Complex.ofReal_eq_zero.mp e.symm)
