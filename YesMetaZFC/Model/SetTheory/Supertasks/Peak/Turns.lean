import YesMetaZFC.Model.SetTheory.Supertasks.Peak.Endpoints

/-! # 两段排列的逆序列在连续三个辅助块上的限制 -/
namespace YesMetaZFC.SetTheory.Supertasks.Peak
open Urn Masks Velleman Hotel Classical

variable {f r : Plan} {i j k t a b c d x : Nat}

defₛ Valley_l (r : Plan) (x : Nat) := 0 < x ∧ r x < r (x-1) ∧ r x < r (x+1)
defₛ Summit_l (r : Plan) (x : Nat) := 0 < x ∧ r (x-1) < r x ∧ r (x+1) < r x
defₛ Turn_l (r : Plan) (x : Nat) := Valley_l r x ∨ Summit_l r x
defₛ Smooth_l (r : Plan) (a b : Nat) := ∀ x, a < x → x+1 < b → ¬ Turn_l r x

theoremₛ grow_island_l (h : Pieces_l (Gone_l f (t+1)) 2) (e : f t = x)
    (no : ¬ Gone_l f t x) (left : ¬ Gone_l f t (x-1)) (right : ¬ Gone_l f t (x+1)) :
    Pieces_l (Gone_l f t) 1 := by
  have new : Tip_l (Gone_l f (t+1)) x := by
    refine ⟨⟨t,Nat.lt_succ_self _,e⟩,fun y => ?_⟩
    rcases (gone_succ_l _ _ _).mp y with u|u
    · exact right u
    omega
  apply drop_l h new (fun a => no a.1)
  rintro i ⟨p,q⟩
  refine ⟨(gone_succ_l _ _ _).mpr (Or.inl p),fun y => ?_⟩
  rcases (gone_succ_l _ _ _).mp y with u|u
  · exact q u
  exact left (by rw [show x-1 = i by omega]; exact p)

structure Probe_l (f r : Plan) (a b : Nat) : Prop where
  perm : Full_l f
  inv : ∀ i, f (r i) = i
  width : Within_l (fun _ => 2) f
  late : ∀ i, a ≤ i → b > i → Gone_l f (r i) 0
  avoid : ∀ t, a ≤ t → t < b → Gone_l f t ≠ (fun i => i < t)

theoremₛ Probe_l.time_l (p : Probe_l f r a b) : Gone_l f t i ↔ r i < t :=
  ⟨fun ⟨_,l,v⟩ => (p.perm.1 (v.trans (p.inv i).symm)) ▸ l,
    fun u => ⟨_,u,p.inv i⟩⟩

theoremₛ Probe_l.valley_l (p : Probe_l f r a b)
    (h : Valley_l r x) (l : a ≤ x) (u : x < b) :
    ∀ y, a ≤ y → y < b → r x ≤ r y := by
  have no : ¬ Gone_l f (r x) x := fun v => Nat.lt_irrefl _ (p.time_l.mp v)
  have left : ¬ Gone_l f (r x) (x-1) := fun v =>
    Nat.not_lt_of_ge (Nat.le_of_lt h.2.1) (p.time_l.mp v)
  have right : ¬ Gone_l f (r x) (x+1) := fun v =>
    Nat.not_lt_of_ge (Nat.le_of_lt h.2.2) (p.time_l.mp v)
  have small := grow_island_l (p.width _) (p.inv _) no left right
  have eq := initial_once_l p.perm (p.late _ l u) small
  have early : r x < a := by
    have hi : ¬ x < r x := by rw [eq] at no; exact no
    exact Nat.lt_of_not_ge fun e => p.avoid _ e (by omega) eq
  intro y v _
  apply Nat.le_of_not_gt
  intro bad
  have s := p.time_l.mpr bad
  rw [eq] at s
  omega

theoremₛ Probe_l.summit_l (p : Probe_l f r a b)
    (h : Summit_l r x) (l : a ≤ x) (u : x < b) :
    ∀ y, a ≤ y → y < b → r y ≤ r x := by
  have no : ¬ Gone_l f (r x) x := fun v => Nat.lt_irrefl _ (p.time_l.mp v)
  have left := p.time_l.mpr h.2.1
  have right := p.time_l.mpr h.2.2
  have e : x-1+1 = x := by have := h.1; omega
  have small := merge_l (k := 1) (p.width _) left ((p.inv x).trans e.symm)
    (by rw [e]; exact right) (by rw [e]; exact no)
  have eq := initial_once_l p.perm (gone_later_l (Nat.le_succ _) (p.late _ l u)) small
  have yes : Gone_l f (r x+1) x := p.time_l.mpr (Nat.lt_succ_self _)
  rw [eq] at yes
  have after : b ≤ r x+1 := Nat.le_of_not_gt fun v => p.avoid _ (by omega) v eq
  intro y _ hi
  have mem : Gone_l f (r x+1) y := by rw [eq]; omega
  exact Nat.le_of_lt_succ (p.time_l.mp mem)

theoremₛ Probe_l.inj_l (p : Probe_l f r a b) : Function.Injective r := by
  intro i j e
  exact (p.inv i).symm.trans ((congrArg f e).trans (p.inv j))

theoremₛ Probe_l.no_three_l (p : Probe_l f r a b) (a1 : a ≤ i)
    (l : i < j) (m : j < k) (a2 : k < b) :
    Turn_l r i → Turn_l r j → Turn_l r k → False := by
  have sep (x y) (c : a ≤ x) (e : x < y) (g : y < b) :
      ¬ (Valley_l r x ∧ Valley_l r y) ∧ ¬ (Summit_l r x ∧ Summit_l r y) := by
    have s := Nat.le_trans c (Nat.le_of_lt e)
    have u := Nat.lt_trans e g
    constructor
    · rintro ⟨h,w⟩
      exact Nat.ne_of_lt e (p.inj_l (Nat.le_antisymm
        (p.valley_l h c u _ s g) (p.valley_l w s g _ c u)))
    rintro ⟨h,w⟩
    exact Nat.ne_of_lt e (p.inj_l (Nat.le_antisymm
      (p.summit_l w s g _ c u) (p.summit_l h c u _ s g)))
  have x := sep _ _ a1 l (Nat.lt_trans m a2)
  have y := sep _ _ (Nat.le_trans a1 (Nat.le_of_lt l)) m a2
  have z := sep _ _ a1 (Nat.lt_trans l m) a2
  unfold Turn_l
  grind

theoremₛ Probe_l.smooth_l (p : Probe_l f r a b) (c d : Nat)
    :
    Smooth_l r a c ∨ Smooth_l r c d ∨ Smooth_l r d b := by
  by_cases h : Smooth_l r a c
  · exact Or.inl h
  by_cases u : Smooth_l r c d
  · exact Or.inr (Or.inl u)
  classical
  have bad {s t} (v : ¬ Smooth_l r s t) : ∃ i, s < i ∧ i+1 < t ∧ Turn_l r i := by
    apply Classical.byContradiction
    exact fun no => v (fun i l m e => no ⟨i,l,m,e⟩)
  obtain ⟨i,v1,v2,v3⟩ := bad h
  obtain ⟨j,w1,w2,w3⟩ := bad u
  exact Or.inr (Or.inr (fun k a1 b1 e =>
    p.no_three_l (i := i) (j := j) (k := k) (by omega) (by omega) (by omega)
      (by omega) v3 w3 e))

defₛ Rising_l (r : Plan) (a b : Nat) := ∀ i j, a ≤ i → i < j → j < b → r i < r j
defₛ Falling_l (r : Plan) (a b : Nat) := ∀ i j, a ≤ i → i < j → j < b → r j < r i

theoremₛ Smooth_l.order_l (p : Smooth_l r a b) (inj : Function.Injective r) :
    Rising_l r a b ∨ Falling_l r a b := by
  have same i (u : a ≤ i) (v : i+1 < b) : r i < r (i+1) ↔ r a < r (a+1) := by
    induction u with
    | refl => exact Iff.rfl
    | @step i l ih =>
      change a ≤ i at l
      have prev := ih (by omega)
      have no := p (i+1) (by omega) v
      have e1 : r i ≠ r (i+1) := fun e => Nat.ne_of_lt (Nat.lt_succ_self i) (inj e)
      have e2 : r (i+1) ≠ r (i+1+1) := fun e => Nat.ne_of_lt (Nat.lt_succ_self (i+1)) (inj e)
      change r (i+1) < r (i+1+1) ↔ _
      unfold Turn_l Valley_l Summit_l at no
      rw [Nat.add_sub_cancel] at no
      omega
  by_cases up : r a < r (a+1)
  · left
    intro i j u v w
    induction v with
    | refl => exact (same _ u w).mpr up
    | @step j l ih =>
      change i+1 ≤ j at l
      exact Nat.lt_trans (ih (by omega)) ((same j (by omega) w).mpr up)
  have down i (u : a ≤ i) (v : i+1 < b) : r (i+1) < r i :=
    Nat.lt_of_le_of_ne (Nat.le_of_not_gt (fun e => up ((same i u v).mp e)))
      fun e => Nat.ne_of_gt (Nat.lt_succ_self i) (inj e)
  right
  intro i j u v w
  induction v with
  | refl => exact down _ u w
  | @step j l ih =>
    change i+1 ≤ j at l
    exact Nat.lt_trans (down j (by omega) w) (ih (by omega))

end YesMetaZFC.SetTheory.Supertasks.Peak
