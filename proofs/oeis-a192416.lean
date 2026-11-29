import OMAStatements.S_oeis_a192416
open OMA.S_oeis_a192416

namespace B4a192416
theorem nth_sf (k n : ℕ) (hc : Nat.count Squarefree n = k) (hn : Squarefree n) :
    Nat.nth Squarefree k = n := by
  rw [← hc]; exact Nat.nth_count hn

theorem n0 : Nat.nth Squarefree 0 = 1 := nth_sf 0 1 (by decide +kernel) (by decide +kernel)
theorem n1 : Nat.nth Squarefree 1 = 2 := nth_sf 1 2 (by decide +kernel) (by decide +kernel)
theorem n2 : Nat.nth Squarefree 2 = 3 := nth_sf 2 3 (by decide +kernel) (by decide +kernel)
theorem n3 : Nat.nth Squarefree 3 = 5 := nth_sf 3 5 (by decide +kernel) (by decide +kernel)
theorem n4 : Nat.nth Squarefree 4 = 6 := nth_sf 4 6 (by decide +kernel) (by decide +kernel)
theorem n5 : Nat.nth Squarefree 5 = 7 := nth_sf 5 7 (by decide +kernel) (by decide +kernel)
theorem n6 : Nat.nth Squarefree 6 = 10 := nth_sf 6 10 (by decide +kernel) (by decide +kernel)

theorem a5 : a 5 = 7 := by simp [a, forming, n4, n5]
theorem a6 : a 6 = 9 := by simp [a, forming, n5, n6]
end B4a192416

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192416.main) := by
  intro h
  have h6 := congrFun h 6
  have h5 := congrFun h 5
  have e : forming a 6 = a 6 - a 6 % (a 6 - a 5) := rfl
  rw [e, B4a192416.a5, B4a192416.a6] at h6
  omega
