import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Pace

/-! # 按稀疏时隙读取目标排列，跳过已经读掉的目标 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

structure Play_l (r σ h f : Plan) : Prop where
  rule : ∀ t, f t =
    if Slot_l r t ∧ ¬ Gone_l f t (σ (r t)) then σ (r t) else h t

variable {b r σ h f cut : Plan} {s t i j k : Nat}

theoremₛ play_l (r σ h : Plan) : ∃ f, Play_l r σ h f := by
  let pick (t : Nat) (P : Bits) := if Slot_l r t ∧ ¬ P (σ (r t)) then σ (r t) else h t
  let U : Nat → Bits := Nat.rec (fun _ => False) fun t P x => P x ∨ x = pick t P
  let f t := pick t (U t)
  have used n : Gone_l f n = U n := by
    induction n with
    | zero =>
      funext x
      change Gone_l f 0 x = False
      apply propext
      simp [Gone_l]
    | succ n ih =>
      refine funext fun x => propext ?_
      rw [gone_succ_l,ih]
  refine ⟨f,⟨fun t => ?_⟩⟩
  rw [used]

theoremₛ Play_l.outside_l (p : Play_l r σ h f) (no : ¬ Slot_l r t) : f t = h t :=
  (p.rule _).trans (ite_eq_right fun a => no a.1)

theoremₛ Play_l.cases_l (p : Play_l r σ h f) (t : Nat) :
    f t = h t ∨ (Slot_l r t ∧ f t = σ (r t) ∧ ¬ Gone_l f t (σ (r t))) := by
  rw [p.rule t]
  split
  · next u => exact Or.inr ⟨u.1,rfl,u.2⟩
  exact Or.inl rfl

theoremₛ Play_l.before_l (p : Play_l r σ h f) (u : Pace_l b r)
    (v : Padding_l r σ cut h) (l : s < t) : f s < h t := by
  rcases p.cases_l s with e | ⟨a,e,_⟩
  · rw [e]
    exact v.strict _ _ l
  rw [e]
  have high := u.le_l (show s+1 ≤ t+1 by omega)
  unfold Slot_l at a
  exact v.clear _ _ (by omega)

theoremₛ Play_l.full_l (p : Play_l r σ h f) (u : Pace_l b r)
    (v : Padding_l r σ cut h) (all : Function.Surjective σ) : Hotel.Full_l f := by
  have apart {s t} (l : s < t) : f s ≠ f t := by
    rcases p.cases_l t with e | ⟨_,e,no⟩
    · rw [e]
      exact Nat.ne_of_lt (p.before_l u v l)
    exact fun y => no ⟨s,l,y.trans e⟩
  constructor
  · intro i j e
    exact Nat.le_antisymm (Nat.le_of_not_gt fun l => apart l e.symm)
      (Nat.le_of_not_gt fun l => apart l e)
  intro x
  obtain ⟨i,rfl⟩ := all x
  obtain ⟨s,a,rfl⟩ := u.slot_l i
  by_cases yes : Gone_l f s (σ (r s))
  · obtain ⟨j,_,y⟩ := yes
    exact ⟨j,y⟩
  exact ⟨s,(p.rule _).trans (ite_eq_left ⟨a,yes⟩)⟩

theoremₛ Play_l.break_l (p : Play_l r σ h f) (v : Padding_l r σ cut h)
    (e : Break_l f i) : Slot_l r i ∨ Slot_l r (i+1) := by
  apply Classical.byContradiction
  intro no
  have a : ¬ Slot_l r i := fun g => no (Or.inl g)
  have c : ¬ Slot_l r (i+1) := fun g => no (Or.inr g)
  exact e (by rw [p.outside_l c,v.next _ c,p.outside_l a])

theoremₛ Play_l.breaks_l (p : Play_l r σ h f) (u : Pace_l b r)
    (v : Padding_l r σ cut h) (n : Nat) : tally_l (Break_l f) n ≤ r n + r (n+1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change tally_l (Break_l f) n + (if Break_l f n then 1 else 0) ≤ r (n+1) + r (n+1+1)
    have one := u.step n
    have two := u.step (n+1)
    split
    · next e =>
      have q := p.break_l v e
      unfold Slot_l at q
      omega
    omega

theoremₛ Play_l.within_l (p : Play_l r σ h f) (u : Pace_l b r)
    (v : Padding_l r σ cut h) (inj : Function.Injective f) : Within_l b f := by
  intro n
  cases n with
  | zero => exact empty_pieces_l _ _
  | succ n =>
    apply (tips_via_order_l inj n).weaken_l
    have a := p.breaks_l u v n
    have d := u.room n
    have l := u.step n
    omega

end YesMetaZFC.SetTheory.Supertasks.Velleman
