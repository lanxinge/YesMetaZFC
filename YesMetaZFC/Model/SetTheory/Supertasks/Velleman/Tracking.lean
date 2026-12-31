import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Play

/-! # 删掉一份可控制的子列后，新旧轨迹逐时刻相同 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

/-- 例外集 D 是填充项的原下标集。除它以外，两个顺序逐时隙一致。 -/
structure Tracks_l (r σ cut f : Plan) (D : Bits) : Prop where
  far : ∀ t, D (f t) → cut t ≤ f t
  ordered : ∀ i j, i < j → D (f i) → D (f j) → f i < f j
  quiet : ∀ t, ¬ Slot_l r t → D (f t)
  hit : ∀ t, Slot_l r t → f t = σ (r t) ∨ (D (f t) ∧ D (σ (r t)))

variable {b r σ h f cut : Plan} {D : Bits} {s t i j k : Nat}

theoremₛ Play_l.tracks_l (p : Play_l r σ h f) (u : Pace_l b r)
    (v : Padding_l r σ cut h) (full : Hotel.Full_l σ) (inj : Function.Injective f) :
    ∃ D, Tracks_l r σ cut f D := by
  let D x := ∃ i, f i = x ∧ f i = h i
  have exactly t : D (f t) ↔ f t = h t :=
    ⟨fun ⟨i,e,y⟩ => inj e ▸ y,fun y => ⟨t,rfl,y⟩⟩
  refine ⟨D,?_,?_,fun t no => (exactly t).mpr (p.outside_l no),?_⟩
  · intro t a
    rw [(exactly t).mp a]
    exact v.far _
  · intro i j l a c
    rw [(exactly _).mp a,(exactly _).mp c]
    exact v.strict _ _ l
  · intro t slot
    by_cases old : Gone_l f t (σ (r t))
    · have e := (p.rule t).trans (ite_eq_right (fun a => a.2 old))
      refine Or.inr ⟨(exactly t).mpr e,?_⟩
      obtain ⟨i,l,eq⟩ := old
      refine ⟨i,eq,?_⟩
      rcases p.cases_l i with yes | ⟨a,y,_⟩
      · exact yes
      have c := full.1 (y.symm.trans eq)
      have d := u.le_l (show i+1 ≤ t from l)
      unfold Slot_l at a
      omega
    exact Or.inl ((p.rule t).trans (ite_eq_left ⟨slot,old⟩))

theoremₛ thinning_l (u : Pace_l b r) (full : Hotel.Full_l σ) (cut : Plan) :
    ∃ f D, Hotel.Full_l f ∧ Within_l b f ∧ Tracks_l r σ cut f D := by
  obtain ⟨h,v⟩ := u.padding_l σ cut
  obtain ⟨f,p⟩ := play_l r σ h
  have perm := p.full_l u v full.2
  obtain ⟨D,y⟩ := p.tracks_l u v full perm.1
  exact ⟨f,D,perm,p.within_l u v perm.1,y⟩

open Arrival Lean.Grind
universe u

theoremₛ Tracks_l.exact_l {M : Type u} [IntModule M] (w : Tracks_l r σ cut f D)
    (u : Pace_l b r) (a : Nat → M) (off : ∀ i, D i → a i = 0) (t : Nat) :
    total_l (a ∘ f) t = total_l (a ∘ σ) (r t) := by
  induction t with
  | zero => rw [u.start]; rfl
  | succ t ih =>
    rw [total_l,ih,Function.comp_apply]
    rcases u.step t with e|e
    · have no : ¬ Slot_l r t := by unfold Slot_l; omega
      rw [e,off _ (w.quiet _ no),AddCommMonoid.add_zero]
    · rw [e,total_l,Function.comp_apply]
      rcases w.hit _ e with y|⟨p,q⟩
      · rw [y]
      rw [off _ p,off _ q]

/-- 给定一次时表，所有在例外集上为零的读数都能精确同步。
最后一行允许任意序列值，包括有限维赋值。 -/
theoremₛ simulate_l (room : ∀ t, 1 ≤ b (t+1)) (esc : Escapes_l b) :
    ∃ r, Pace_l b r ∧ ∀ σ, Hotel.Full_l σ → ∀ cut,
      ∃ f D, Hotel.Full_l f ∧ Within_l b f ∧ Tracks_l r σ cut f D ∧
        ∀ {M : Type u} [IntModule M] (a : Nat → M), (∀ i, D i → a i = 0) →
          ∀ t, total_l (a ∘ f) t = total_l (a ∘ σ) (r t) := by
  obtain ⟨r,u⟩ := pace_l room esc
  refine ⟨r,u,fun σ full cut => ?_⟩
  obtain ⟨f,D,g,a,w⟩ := thinning_l u full cut
  exact ⟨f,D,g,a,w,fun z v => w.exact_l u z v⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman
