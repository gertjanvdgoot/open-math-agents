import OMAStatements.S_mo_407359
import Mathlib

namespace OMA.B2407359
open Finset OMA.S_mo_407359

lemma card_samples (n k d : ℕ) : (samples n k d).card = (n.choose d) ^ k := by
  unfold samples
  rw [Fintype.card_piFinset]
  simp [card_powersetCard]

lemma ind_eq {n k : ℕ} (A : Fin k → Finset (Fin n)) :
    (if univ.biUnion A = univ then (1:ℤ) else 0) =
      ∑ T ∈ (univ : Finset (Fin n)).powerset, if (∀ i, Disjoint (A i) T) then (-1:ℤ) ^ T.card else 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := (univ \ univ.biUnion A))
  have h2 : (∑ T ∈ (univ \ univ.biUnion A).powerset, (-1:ℤ) ^ T.card) =
      ∑ T ∈ (univ : Finset (Fin n)).powerset, if (∀ i, Disjoint (A i) T) then (-1:ℤ) ^ T.card else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T
    rw [mem_powerset, mem_filter, mem_powerset, Finset.subset_sdiff]
    constructor
    · rintro ⟨-, hT⟩
      exact ⟨subset_univ _, fun i => Disjoint.mono_left (Finset.subset_biUnion_of_mem A (mem_univ i)) hT.symm⟩
    · rintro ⟨-, hT⟩
      exact ⟨subset_univ _, (disjoint_biUnion_right _ _ _).2 fun i _ => (hT i).symm⟩
  rw [← h2, h]
  have : (univ \ univ.biUnion A = ∅) ↔ univ.biUnion A = univ := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h => eq_univ_of_forall fun x => h (mem_univ x), fun h => by rw [h]⟩
  simp only [this]

lemma card_cov (n k d : ℕ) : ((covering n k d).card : ℤ) =
    ∑ r ∈ range (n + 1), (-1 : ℤ) ^ r * (n.choose r : ℤ) * ((n - r).choose d : ℤ) ^ k := by
  unfold covering
  rw [card_filter]
  push_cast
  simp_rw [ind_eq]
  rw [Finset.sum_comm]
  have key : ∀ T ∈ (univ : Finset (Fin n)).powerset,
      (∑ A ∈ samples n k d, if (∀ i, Disjoint (A i) T) then (-1:ℤ) ^ T.card else 0)
        = (-1:ℤ) ^ T.card * ((n - T.card).choose d : ℤ) ^ k := by
    intro T _
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have : (samples n k d).filter (fun A => ∀ i, Disjoint (A i) T) =
        Fintype.piFinset fun _ : Fin k => powersetCard d Tᶜ := by
      ext A
      simp only [samples, mem_filter, Fintype.mem_piFinset, mem_powersetCard, subset_univ, true_and,
        subset_compl_iff_disjoint_right]
      constructor
      · rintro ⟨h1, h3⟩ i
        exact ⟨h3 i, h1 i⟩
      · intro h
        exact ⟨fun i => (h i).2, fun i => (h i).1⟩
    rw [this, Fintype.card_piFinset]
    simp [card_powersetCard, card_compl]
    ring
  rw [Finset.sum_congr rfl key]
  rw [Finset.sum_powerset_apply_card (fun m => (-1:ℤ) ^ m * ((n - m).choose d : ℤ) ^ k)]
  rw [card_univ, Fintype.card_fin]
  apply sum_congr rfl
  intro r _
  rw [nsmul_eq_mul]
  push_cast
  ring

lemma card_cov_nat (n k d : ℕ) : ((covering n k d).card : ℚ) =
    ∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * ((n - r).choose d : ℚ) ^ k := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (card_cov n k d)
  simpa using h

end OMA.B2407359

theorem OMA.solution : type_of% @OMA.S_mo_407359.main := by
  intro n k d hd
  unfold OMA.S_mo_407359.coverProbability
  rw [OMA.B2407359.card_cov_nat, OMA.B2407359.card_samples]
  push_cast
  rfl
