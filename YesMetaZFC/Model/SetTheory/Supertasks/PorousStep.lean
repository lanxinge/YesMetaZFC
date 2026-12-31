import YesMetaZFC.Model.SetTheory.Supertasks.PorousResponses

/-! # 上多孔覆盖的单步避让

第 k 步只需保护先前未能离开的前若干集合。
为本步的 r 位和可能空洞的 k 位合计预留 r+k 的稳健性。
这个估计覆盖本次添加位置之间和最后一个位置之后的全部前缀。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical

variable {x D A : Bits} {k n a r : Nat} {U : Family} {C : Nat → Family}

private theorem interval_size_l (n k : Nat) : Size_l (fun i => n ≤ i ∧ i < n+k) k := by
  intro m
  have e : tally_l (fun i => n ≤ i ∧ i < n+k) m = min (m-n) k := by
    induction m with
    | zero => simp [tally_l]
    | succ m ih => rw [tally_l,ih]; split <;> omega
  rw [e]
  exact Nat.min_le_right _ _

theoremₛ Robust_l.no_hole_l (h : Robust_l U x (r+k) a) (endX : Bounded_l x a)
    (sm : Size_l D r) (late : Late_l D a) (l : a ≤ n) :
    ¬ Hole_l U (Plus_l x D) k n := by
  rintro ⟨y,e,no⟩
  let G i := a ≤ i ∧ i < n+k ∧ y i
  have bound : Size_l G (r+k) := by
    intro m
    have incl i (s : G i) : D i ∨ (n ≤ i ∧ i < n+k) := by
      by_cases u : i < n
      · exact Or.inl (((e i u).mp s.2.2).resolve_left
          (fun yes => Nat.not_lt_of_ge s.1 (endX _ yes)))
      exact Or.inr ⟨Nat.le_of_not_gt u,s.2.1⟩
    exact Nat.le_trans (tally_cover_l incl m) (Nat.add_le_add (sm m) (interval_size_l n k m))
  apply no
  apply (h G bound (fun _ t => t.1) (n+k)).prefix_l
  intro i u
  by_cases b : a ≤ i
  · exact ⟨fun v => v.elim (fun t => (Nat.not_lt_of_ge b (endX _ t)).elim)
      (fun t => t.2.2),fun v => Or.inr ⟨b,u,v⟩⟩
  · have v := e i (by omega)
    have p : ¬ D i := fun w => b (late _ w)
    simpa only [Plus_l,G,b,p,false_and,or_false] using v.symm

structure State_l (A : Bits) where
  x : Bits
  stop : Nat
  small : Bounded_l x stop
  within : Fits_l x A

defₛ Eligible_l (C : Nat → Family) (s : State_l A) (i : Nat) :=
  Live_l (C i) s.x s.stop ∧ ∃ r, Escape_l (C i) s.x r

/-- cut 是本轮可能最早改动的下标。 -/
structure Step_l (C : Nat → Family) (k : Nat) (s t : State_l A) (cut j : Nat) : Prop where
  later : s.stop < cut
  tall : cut ≤ t.stop
  keep : Prefix_l cut t.x s.x
  remove : j ≤ k → Live_l (C j) s.x s.stop ∧ ¬ Live_l (C j) t.x t.stop
  guards : ∀ i, i < j → Live_l (C i) s.x s.stop → ∀ m, cut ≤ m → ¬ Hole_l (C i) t.x k m

theoremₛ first_l (P : Bits) (k : Nat) :
    ∃ j, (j ≤ k → P j) ∧ (∀ i, i < j → ¬ P i) ∧ (k < j → j = k+1) := by
  induction k with
  | zero =>
    by_cases v : P 0
    · exact ⟨0,fun _ => v,fun _ s => (Nat.not_lt_zero _ s).elim,by omega⟩
    · exact ⟨1,fun l => (by omega : False).elim,fun i l => by rwa [show i = 0 by omega],
        fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨j,g,l,e⟩ := ih
    by_cases a : j ≤ k
    · exact ⟨j,fun _ => g a,l,by omega⟩
    have eq := e (by omega)
    subst j
    by_cases h : P (k+1)
    · exact ⟨k+1,fun _ => h,l,by omega⟩
    refine ⟨k+2,fun v => (by omega : False).elim,fun i q => ?_,fun _ => rfl⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with rfl|x
    · exact h
    exact l i x

theoremₛ guards_l (s : State_l A) {j : Nat}
    (none : ∀ i, i < j → ¬ Eligible_l C s i) (d : Nat) :
    ∃ cut, s.stop < cut ∧ ∀ i, i < j → Live_l (C i) s.x s.stop →
      Robust_l (C i) s.x d cut := by
  have one i : ∃ b, i < j → Live_l (C i) s.x s.stop → Robust_l (C i) s.x d b := by
    by_cases h : i < j ∧ Live_l (C i) s.x s.stop
    · obtain ⟨b,v⟩ := robust_l (r := d) (U := C i) (x := s.x) (fun esc =>
        none i h.1 ⟨h.2,d,esc⟩)
      exact ⟨b,fun _ _ => v⟩
    exact ⟨0,fun p q => (h ⟨p,q⟩).elim⟩
  obtain ⟨b,v⟩ := Classical.axiomOfChoice one
  obtain ⟨m,h⟩ := finite_bound_l b j
  refine ⟨s.stop+m+1,by omega,fun i l r => (v i l r).later_l ?_⟩
  have := h i l
  omega

theoremₛ Responds_l.step_l (ready : Responds_l A C) (s : State_l A) (k : Nat) :
    ∃ t cut j, Step_l C k s t cut j := by
  obtain ⟨j,h,none,_⟩ := first_l (Eligible_l C s) k
  have pick : ∃ r, j ≤ k → Escape_l (C j) s.x r := by
    by_cases l : j ≤ k
    · exact (h l).2.imp fun _ u _ => u
    exact ⟨0,fun v => (l v).elim⟩
  obtain ⟨r,e⟩ := pick
  obtain ⟨cut,high,safe⟩ := guards_l s none (r+k)
  have change : ∃ D, Size_l D r ∧ Late_l D cut ∧ Fits_l D A ∧
      ∃ b, j ≤ k → ¬ Live_l (C j) (Plus_l s.x D) b := by
    by_cases u : j ≤ k
    · obtain ⟨D,sm,v,w,b,no⟩ := ready _ _ s.small j r (e u) cut
      exact ⟨D,sm,v,w,b,fun _ => no⟩
    exact ⟨_,empty_size_l _,fun _ v => v.elim,fun _ v => v.elim,0,fun a => (u a).elim⟩
  obtain ⟨D,sm,v,w,b,no⟩ := change
  obtain ⟨m,q⟩ := sm.finite_l
  have old : Bounded_l s.x cut := fun i u => Nat.lt_trans (s.small i u) high
  let t : State_l A := ⟨Plus_l s.x D,cut+b+m,fun i y => y.elim
    (fun p => by have := old i p; omega) (fun p => by have := q i p; omega),
    fun i y => y.elim (s.within i) (w i)⟩
  refine ⟨t,cut,j,high,by dsimp [t]; omega,?_,?_,?_⟩
  · exact fun i l => or_iff_left (fun a => Nat.not_lt_of_ge (v i a) l)
  · exact fun l => ⟨(h l).1,fun y => no l (y.le_l (by dsimp [t]; omega))⟩
  · exact fun i l a _ z => (safe i l a).no_hole_l old sm v z

end YesMetaZFC.SetTheory.Supertasks.Porosity
