import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Width

/-! # 配对位置的三种净增量 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

def new_l (stamp : Plan) (U : Path) (s t i : Nat) : Rat :=
  if s ≤ stamp i ∧ stamp i < t then step_l U i else 0

defₛ Alone_l (C : Clock) (a b s t : Nat) :=
  (∀ i, a ≤ i → i < b → In_l (C.u i) s t ∧ ¬ In_l (C.v i) s t) ∨
  (∀ i, a ≤ i → i < b → In_l (C.v i) s t ∧ ¬ In_l (C.u i) s t)

variable {C : Clock} {U : Path} {s t a b i : Nat}

theoremₛ increment_l (p : Plan) (U : Path) (h : s ≤ t) (i : Nat) :
    (if p i < t then step_l U i else 0) - (if p i < s then step_l U i else 0) =
      new_l p U s t i := by
  unfold new_l
  split <;> split <;> split <;> first | omega | grind

theoremₛ part_change_l (C : Clock) (U : Path) (h : s ≤ t) (i : Nat) :
    part_l C U t i - part_l C U s i =
      new_l C.u U s t i - new_l C.v U s t i := by
  rw [← increment_l C.u U h,← increment_l C.v U h]
  unfold part_l
  grind

theoremₛ offset_l (C : Clock) (U : Path) (l : a ≤ b) (p : Path)
    (h : ∀ i, a ≤ i → i < b → part_l C U t i - part_l C U s i = step_l p i) :
    segment_l C U a b t - segment_l C U a b s = p b - p a := by
  let V i := value_l C U t i - value_l C U s i
  have v : ∀ i, a ≤ i → i < b → step_l V i = step_l p i := by
    intro i m n
    rw [← h i m n,step_l]
    unfold V
    rw [value_next_l,value_next_l]
    grind
  have e := telescopes_l l V p v
  unfold V at e
  unfold segment_l
  grind

theoremₛ Alone_l.effect_l (h : Alone_l C a b s t) (U : Path) (l : a ≤ b) (q : s ≤ t) :
    segment_l C U a b t - segment_l C U a b s = U b - U a ∨
    segment_l C U a b t - segment_l C U a b s = -(U b - U a) := by
  rcases h with h|h
  · left
    refine offset_l C U l U (fun i v e => ?_)
    obtain ⟨x,y⟩ := h i v e
    unfold In_l at *
    rw [part_change_l _ _ q,new_l,new_l,ite_eq_left x,ite_eq_right y]
    grind
  right
  have z : -(U b-U a) = -U b - -U a := by grind
  rw [z]
  refine offset_l C U l (fun i => -U i) (fun i v e => ?_)
  obtain ⟨x,y⟩ := h i v e
  unfold In_l at *
  rw [part_change_l _ _ q,new_l,new_l,ite_eq_left x,ite_eq_right y,step_l,step_l]
  grind

theoremₛ flat_values_l (h : Flat_l C t a b) (U : Path) (l : a ≤ b) :
    segment_l C U a b t = 0 ∨ segment_l C U a b t = U b-U a ∨
    segment_l C U a b t = -(U b-U a) := by
  let f i := (if C.u a < t then U i else 0) - (if C.v a < t then U i else 0)
  have v : ∀ i, a ≤ i → i < b → step_l (value_l C U t) i = step_l f i := by
    intro i u g
    obtain ⟨x,y⟩ := h i u g
    simp only [step_l,value_next_l,part_l,x,y,f]
    split <;> split <;> grind
  change value_l C U t b - _ = _ ∨ value_l C U t b - _ = _ ∨ value_l C U t b - _ = _
  rw [telescopes_l l _ _ v]
  unfold f
  split <;> split <;> grind

theoremₛ flat_change_l (p : Flat_l C s a b) (q : Flat_l C t a b)
    (u : s ≤ t) (l : a ≤ b) (U : Path) :
    segment_l C U a b t = segment_l C U a b s ∨ Alone_l C a b s t := by
  have same i (v : a ≤ i) (h : i < b) :
      (In_l (C.u i) s t ↔ In_l (C.u a) s t) ∧
      (In_l (C.v i) s t ↔ In_l (C.v a) s t) := by
    have x := p i v h
    have y := q i v h
    unfold Same_l at *
    unfold In_l
    omega
  by_cases e : In_l (C.u a) s t ↔ In_l (C.v a) s t
  · left
    apply across_l l
    intro i v h
    have both := (same i v h).1.trans (e.trans (same i v h).2.symm)
    have change := part_change_l C U u i
    unfold In_l at both
    simp only [new_l,both] at change
    grind
  right
  unfold Alone_l
  by_cases x : In_l (C.u a) s t
  · exact Or.inl fun i v h => ⟨(same i v h).1.mpr x,
      fun r => e (iff_of_true x ((same i v h).2.mp r))⟩
  have z := Classical.byContradiction fun y => e (iff_of_false x y)
  exact Or.inr fun i v h => ⟨(same i v h).2.mpr z,fun r => x ((same i v h).1.mp r)⟩

theoremₛ Alone_l.restrict_l (h : Alone_l C a b s t) {x y}
    (p : a ≤ x) (q : y ≤ b) : Alone_l C x y s t := by
  rcases h with u|u
  · exact Or.inl fun i l v => u i (Nat.le_trans p l) (Nat.lt_of_lt_of_le v q)
  · exact Or.inr fun i l v => u i (Nat.le_trans p l) (Nat.lt_of_lt_of_le v q)

end YesMetaZFC.SetTheory.Supertasks.Velleman
