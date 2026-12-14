import OMAStatements.S_mo_91483
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

namespace RigidSix

abbrev V := Fin 6
def edge (i j : V) : Bool := decide
  ((i.val+1 = j.val ∧ j.val ≤ 4) ∨ (j.val+1 = i.val ∧ i.val ≤ 4) ∨
   (i = 5 ∧ (j = 2 ∨ j = 3)) ∨ (j = 5 ∧ (i = 2 ∨ i = 3)))

def graph : SimpleGraph V where
  Adj i j := edge i j
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def count (w : V → ℕ) (i : V) := ∑ j : V, if edge i j then w j else 0
def d := count (fun _ => 1)

lemma inv (p : graph ≃g graph) (w : V → ℕ) (hw : ∀ i, w (p i) = w i) (i : V) :
    count w (p i) = count w i := by
  unfold count
  rw [← Equiv.sum_comp p.toEquiv]
  apply Finset.sum_congr rfl
  intro j _
  have e : edge (p i) (p j) = true ↔ edge i j = true := p.map_adj_iff
  change (if edge (p i) (p j) then w (p j) else 0) = _
  simp only [e,hw]

end RigidSix

open RigidSix

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_91483.main := by
  refine ⟨graph, fun p => ?_⟩
  have hd : ∀ i, d (p i) = d i := inv p _ (fun _ => rfl)
  have he : ∀ i j : V, d i = d j → count d i = count d j → i = j := by decide
  ext i
  exact congrArg Fin.val (he _ _ (hd i) (inv p d hd i))
