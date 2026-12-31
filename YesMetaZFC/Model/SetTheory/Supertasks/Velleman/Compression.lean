import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Returns

/-! # 删除任意位置的零项，保持有界段数的收敛读数 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Hotel Arrival Lean.Grind
universe u

/-- 在 g(i) 位置放 a(i)，其余放零。 -/
structure Pad_l {M : Type u} [IntModule M] (g : Plan) (a z : Nat → M) : Prop where
  on : ∀ i, z (g i) = a i
  off : ∀ j, (∀ i, g i ≠ j) → z j = 0

variable {M : Type u} [IntModule M]
variable {a z : Nat → M} {g f p : Plan} {i j k n t : Nat}

theoremₛ Starts_l.strict_l (h : Starts_l g) : Strict_l g :=
  fun _ _ l => Nat.lt_of_lt_of_le (h.2 _) (h.le_l l)

theoremₛ pad_l (h : Starts_l g) (a : Nat → M) : ∃ z, Pad_l g a z := by
  obtain ⟨j,p⟩ := Classical.axiomOfChoice h.index_l
  let z i := if g (j i) = i then a (j i) else 0
  refine ⟨z,fun k => ?_,fun i no => ite_eq_right (no _)⟩
  have e : j (g k) = k := by
    obtain ⟨l,r⟩ := p (g k)
    exact Nat.le_antisymm (Nat.le_of_not_gt fun w => Nat.not_lt_of_ge l (h.strict_l _ _ w))
      (Nat.le_of_not_gt fun w => Nat.not_lt_of_ge (h.le_l w) r)
  simp [z,e]

defₛ Mark_l (g f : Plan) (t : Nat) := ∃ i, g i = f t
noncomputable def seen_l (g f : Plan) (t : Nat) := tally_l (Mark_l g f) t

structure Compress_l (g f p : Plan) : Prop where
  order : ∀ t i, g i = f t → p (seen_l g f t) = i
  hits : ∀ k, ∃ t, seen_l g f t = k ∧ g (p k) = f t

theoremₛ marks_l (h : Starts_l g) (q : Full_l f) : Infinitely_l (Mark_l g f) := by
  intro n
  obtain ⟨b,u⟩ := finite_bound_l f n
  obtain ⟨i,v⟩ := q.2 (g b)
  have high := h.high_l b
  exact ⟨i,Nat.le_of_not_gt fun l => by have := u i l; omega,b,v.symm⟩

theoremₛ compress_l (h : Starts_l g) (q : Full_l f) : ∃ p, Compress_l g f p := by
  have pick k : ∃ i t, seen_l g f t = k ∧ g i = f t := by
    obtain ⟨t,⟨i,e⟩,w⟩ := cofinal_rank_l (marks_l h q) k
    exact ⟨i,t,w,e⟩
  obtain ⟨p,u⟩ := Classical.axiomOfChoice pick
  refine ⟨p,?_,u⟩
  intro t i e
  obtain ⟨s,y,m⟩ := u (seen_l g f t)
  have eq : s = t := same_rank_l (P := Mark_l g f) ⟨_,m⟩ ⟨_,e⟩ y
  exact h.strict_l.injective_l (m.trans ((congrArg f eq).trans e.symm))

theoremₛ Compress_l.full_l (c : Compress_l g f p) (q : Full_l f) : Full_l p := by
  constructor
  · intro i j e
    obtain ⟨s,v,w⟩ := c.hits i
    obtain ⟨t,y,z⟩ := c.hits j
    have m := q.1 (w.symm.trans ((congrArg g e).trans z))
    exact v.symm.trans ((congrArg (seen_l g f) m).trans y)
  intro i
  obtain ⟨t,e⟩ := q.2 (g i)
  exact ⟨_,c.order _ _ e.symm⟩

theoremₛ Compress_l.set_l (c : Compress_l g f p) (t : Nat) :
    Gone_l p (seen_l g f t) = Gone_l f t ∘ g := by
  funext i
  apply propext
  constructor
  · rintro ⟨k,l,rfl⟩
    obtain ⟨s,v,w⟩ := c.hits k
    have lt : s < t := Nat.lt_of_not_ge fun y =>
      Nat.not_lt_of_ge (Nat.le_trans (tally_bound_l (Mark_l g f) y) (Nat.le_of_eq v)) l
    exact ⟨s,lt,w.symm⟩
  rintro ⟨j,l,e⟩
  exact ⟨_,tally_lt_l (P := Mark_l g f) ⟨i,e.symm⟩ l,c.order j i e.symm⟩

theoremₛ Compress_l.bounded_l (c : Compress_l g f p) (h : Starts_l g) (b : Bounded_l f) :
    Bounded_l p := by
  obtain ⟨K,u⟩ := b
  refine ⟨K,fun k n => ?_⟩
  obtain ⟨t,v,_⟩ := c.hits k
  rw [← v,c.set_l]
  exact Nat.le_trans (h.strict_l.changes_l _ n) (u _ _)

theoremₛ Compress_l.sum_l (c : Compress_l g f p) (v : Pad_l g a z) (t : Nat) :
    total_l (z ∘ f) t = total_l (a ∘ p) (seen_l g f t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have step : seen_l g f (t+1) = seen_l g f t + if Mark_l g f t then 1 else 0 := rfl
    rw [total_l,ih,step,Function.comp_apply]
    by_cases yes : Mark_l g f t
    · rw [ite_eq_left yes,total_l,Function.comp_apply]
      obtain ⟨i,e⟩ := yes
      rw [c.order _ _ e,← e,v.on]
    rw [ite_eq_right yes,v.off (f t) (fun i e => yes ⟨i,e⟩)]
    grind

theoremₛ Compress_l.cofinal_l (c : Compress_l g f p) (k : Nat) :
    ∃ t, k ≤ t ∧ seen_l g f t = k := by
  obtain ⟨t,h,_⟩ := c.hits k
  have v := tally_compl_l (Mark_l g f) t
  exact ⟨t,by unfold seen_l at h; omega,h⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman
