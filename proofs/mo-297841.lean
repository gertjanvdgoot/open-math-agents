import OMAStatements.S_mo_297841

open OMA.S_mo_297841

namespace Flips

def flip (f : ℕ → Bool) : List Bool → List Bool
  | [] => []
  | b :: l => (b ^^ f 0) :: flip (fun i => f (i+1)) l

lemma twice (f : ℕ → Bool) (u : List Bool) : flip f (flip f u) = u := by
  induction u generalizing f with
  | nil => rfl
  | cons b l ih =>
    simp only [flip, ih, List.cons.injEq, and_true]
    cases b <;> cases f 0 <;> rfl

lemma pref (f : ℕ → Bool) (u v : List Bool) : u <+: v → flip f u <+: flip f v := by
  induction u generalizing f v with
  | nil => simp [flip]
  | cons b l ih =>
    cases v with
    | nil => simp
    | cons c t =>
      intro h
      obtain ⟨rfl,ht⟩ := List.cons_prefix_cons.mp h
      exact List.cons_prefix_cons.mpr ⟨rfl,ih _ _ ht⟩

def aut (f : ℕ → Bool) : BinaryTreeAut :=
  ⟨⟨flip f,flip f,twice f,twice f⟩, fun u v => ⟨pref f u v, fun h => by
    change flip f u <+: flip f v at h
    simpa only [twice] using pref f _ _ h⟩⟩

lemma inj : Function.Injective aut := by
  intro f g e
  have h : ∀ l, flip f l = flip g l := fun l =>
    congrArg (fun p : BinaryTreeAut => p.val l) e
  clear e
  funext n
  induction n generalizing f g with
  | zero => simpa [flip] using h [false]
  | succ n ih =>
    apply ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
    intro l
    exact (List.cons.inj (h (false :: l))).2

end Flips

theorem OMA.solution : type_of% @OMA.S_mo_297841.main := by
  refine ⟨?_,Flips.aut,Flips.inj,Flips.twice⟩
  intro hc
  have h := Flips.inj.countable
  obtain ⟨p,hp⟩ := countable_iff_exists_surjective.mp h
  obtain ⟨n,hn⟩ := hp (fun i => !(p i i))
  have e := congrFun hn n
  cases h' : p n n <;> simp [h'] at e
