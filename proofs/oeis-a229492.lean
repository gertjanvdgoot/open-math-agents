import OMAStatements.S_oeis_a229492
import Mathlib

namespace OMA.B2A229492
open OMA.S_oeis_a229492

lemma reps_eq (N : ℕ) (hN : N % 2 = 0) (h4 : 4 < N) : reps true N = reps false N := by
  unfold reps
  apply Finset.filter_congr
  intro p hp
  constructor
  · intro h; exact ⟨h.1, h.2.1, h.2.2.1, fun h' => by simp at h'⟩
  · rintro ⟨h1, h2, h3, -⟩
    refine ⟨h1, h2, h3, fun _ => ?_⟩
    rcases h2.eq_two_or_odd with h | h
    · subst h
      rcases h3.eq_two_or_odd with h' | h' <;> omega
    · exact ⟨h, by omega⟩

lemma r2t : reps true 2 = ∅ := by decide
lemma r4t : reps true 4 = ∅ := by decide
lemma r2f : reps false 2 = ∅ := by decide
lemma r4f : reps false 4 = {2} := by decide

abbrev S0 (n : ℕ) : Set ℕ := {N | 4 < N ∧ N % 2 = 0 ∧ (reps true N).card = n}

lemma S0_eq (n : ℕ) : {N | 4 < N ∧ N % 2 = 0 ∧ (reps false N).card = n} = S0 n := by
  ext N
  simp only [Set.mem_setOf_eq, S0]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [reps_eq N h2 h1]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← reps_eq N h2 h1]; exact h3⟩

lemma fiber_split (b : Bool) (n : ℕ) : fiber b n =
    ({N | 4 < N ∧ N % 2 = 0 ∧ (reps b N).card = n}) ∪
      ({N | (N = 2 ∨ N = 4) ∧ (reps b N).card = n}) := by
  ext N
  simp only [fiber, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨h0, h1, h2⟩
    by_cases h : 4 < N
    · exact Or.inl ⟨h, h1, h2⟩
    · right
      refine ⟨?_, h2⟩
      omega
  · rintro (⟨h, h1, h2⟩ | ⟨h, h2⟩)
    · exact ⟨by omega, h1, h2⟩
    · exact ⟨by omega, by omega, h2⟩


lemma ft (n : ℕ) : fiber true n = S0 n ∪ {N | (N = 2 ∨ N = 4) ∧ (reps true N).card = n} := by
  rw [fiber_split]

lemma ff (n : ℕ) : fiber false n = S0 n ∪ {N | (N = 2 ∨ N = 4) ∧ (reps false N).card = n} := by
  rw [fiber_split, S0_eq]

lemma Tt0 : {N | (N = 2 ∨ N = 4) ∧ (reps true N).card = 0} = ({2, 4} : Set ℕ) := by
  ext N
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by rw [r2t]; rfl⟩
    · exact ⟨Or.inr rfl, by rw [r4t]; rfl⟩

lemma Ttpos (n : ℕ) (hn : n ≠ 0) : {N | (N = 2 ∨ N = 4) ∧ (reps true N).card = n} = ∅ := by
  ext N
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨rfl | rfl, h⟩
  · rw [r2t] at h; simp at h; omega
  · rw [r4t] at h; simp at h; omega

lemma Tf0 : {N | (N = 2 ∨ N = 4) ∧ (reps false N).card = 0} = ({2} : Set ℕ) := by
  ext N
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · rfl
    · rw [r4f] at h; simp at h
  · rintro rfl
    exact ⟨Or.inl rfl, by rw [r2f]; rfl⟩

lemma Tf1 : {N | (N = 2 ∨ N = 4) ∧ (reps false N).card = 1} = ({4} : Set ℕ) := by
  ext N
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · rw [r2f] at h; simp at h
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, by rw [r4f]; rfl⟩

lemma Tfpos (n : ℕ) (hn : 2 ≤ n) : {N | (N = 2 ∨ N = 4) ∧ (reps false N).card = n} = ∅ := by
  ext N
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨rfl | rfl, h⟩
  · rw [r2f] at h; simp at h; omega
  · rw [r4f] at h; simp at h; omega

lemma disj (n : ℕ) (T : Set ℕ) (hT : ∀ N ∈ T, N ≤ 4) : Disjoint (S0 n) T := by
  rw [Set.disjoint_left]
  intro N hN hT'
  have := hT N hT'
  have := hN.1
  omega

lemma d24 (n : ℕ) : Disjoint (S0 n) ({2, 4} : Set ℕ) :=
  disj n _ (by intro N hN; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hN; omega)

lemma d2 (n : ℕ) : Disjoint (S0 n) ({2} : Set ℕ) :=
  disj n _ (by intro N hN; simp only [Set.mem_singleton_iff] at hN; omega)

lemma d4 (n : ℕ) : Disjoint (S0 n) ({4} : Set ℕ) :=
  disj n _ (by intro N hN; simp only [Set.mem_singleton_iff] at hN; omega)

lemma enc2 (e : ℕ∞) : e + 2 = 2 ↔ e = 0 := by
  induction e using ENat.recTopCoe with
  | top => simp
  | coe n => norm_cast; omega

lemma gold_iff : goldbach ↔ S0 0 = ∅ := by
  constructor
  · intro gb
    rw [Set.eq_empty_iff_forall_notMem]
    intro N hN
    obtain ⟨h4, h2, hc⟩ := hN
    obtain ⟨p, q, hp, hq, hsum⟩ := gb N (by omega) h2
    have hne : (reps false N).Nonempty := by
      rcases le_total p q with hpq | hpq
      · refine ⟨p, ?_⟩
        simp only [reps, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, hp, by rw [show N - p = q by omega]; exact hq, fun h => by simp at h⟩
      · refine ⟨q, ?_⟩
        simp only [reps, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, hq, by rw [show N - q = p by omega]; exact hp, fun h => by simp at h⟩
    rw [reps_eq N h2 h4, Finset.card_eq_zero] at hc
    exact hne.ne_empty hc
  · intro h N hN h2
    by_cases h4 : N = 4
    · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩
    · have h4' : 4 < N := by omega
      have hmem : N ∉ S0 0 := by rw [h]; simp
      have hc : (reps true N).card ≠ 0 := fun hc => hmem ⟨h4', h2, hc⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hc)
      simp only [reps, Finset.mem_filter, Finset.mem_range] at hp
      exact ⟨p, N - p, hp.2.2.1, hp.2.2.2.1, by omega⟩

end OMA.B2A229492

theorem OMA.solution : type_of% @OMA.S_oeis_a229492.main := by
  open OMA.S_oeis_a229492 OMA.B2A229492 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ft, Tt0, Set.encard_union_eq (d24 0), Set.encard_pair (by norm_num), enc2,
      Set.encard_eq_zero, gold_iff]
  · rw [ft, Tt0, ff, Tf0, Set.encard_union_eq (d24 0), Set.encard_union_eq (d2 0),
      Set.encard_pair (by norm_num), Set.encard_singleton, add_assoc, one_add_one_eq_two]
  · rw [ff, Tf1, ft, Ttpos 1 (by norm_num), Set.union_empty, Set.encard_union_eq (d4 1),
      Set.encard_singleton]
  · intro n hn
    rw [ft, ff, Ttpos n (by omega), Tfpos n hn]
