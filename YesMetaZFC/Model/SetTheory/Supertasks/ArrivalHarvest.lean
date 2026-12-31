import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalTrim

/-! # 把任意晚的固定质量合成一个无界子列

每次合并都使用与以前不重叠的新批次，且先舍去固定数目的最前项。
构造始终满足原始的每时刻容量，不放大约束。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M]

defₛ Arch_l (M : Type u) [IntModule M] [LT M] :=
  ∀ δ : M, 0 < δ → ∀ t : M, ∃ n, t < total_l (fun _ => δ) n

structure Piece_l (b : Plan) (a : Nat → M) where
  points : Bits
  stop : Nat
  bounded : End_l points stop
  room : Reserve_l b points
  positive : Positive_l a points

variable {a : Nat → M} {D P : Bits} {c δ : M} {b : Plan}

omit [LT M] [Std.LawfulOrderLT M] [Std.IsLinearOrder M] [OrderedAdd M] in
theoremₛ empty_l (growth : Front_l b) (a : Nat → M) :
    ∃ p : Piece_l b a, mass_l a p.points p.stop = 0 := by
  have e : Reserve_l b (fun _ => False) := fun n => by
    rw [tally_empty_l,Nat.add_zero]
    exact growth.1 n
  exact ⟨⟨_,0,fun _ h => h.elim,e,fun _ h => h.elim⟩,rfl⟩

theoremₛ Stock_l.step_l (h : Stock_l b a c) (shrink : Shrink_l M)
    (null : Limit_l a 0) (pd : 0 < δ) (v : δ+δ < c) (s : Piece_l b a) :
    ∃ t : Piece_l b a, (∀ i, s.points i → t.points i) ∧
      mass_l a s.points s.stop + δ ≤ mass_l a t.points t.stop := by
  obtain ⟨m,thin⟩ := tail_l shrink null s.stop _ pd
  obtain ⟨D,n,late,e,u,p,g⟩ := h (s.stop+m)
  have small : mass_l a (First_l D s.stop) n < δ :=
    thin _ (fun i t => Nat.le_trans (Nat.le_add_left _ _) (late _ t.1)) _
      (by rw [(trim_count_l _ _ _).2]; exact Nat.min_le_left _ _)
  let Q := Trim_l D s.stop
  let B i := s.points i ∨ Q i
  have present : Positive_l a Q := fun _ w => p _ w.1
  have disj i (w : s.points i) : ¬ Q i := fun x => by
    have := late _ x.1
    have := s.bounded i w
    omega
  have bound : End_l B (s.stop+n) := by
    rintro i (t|t)
    · exact Nat.lt_of_lt_of_le (s.bounded i t) (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (e i t.1) (Nat.le_add_left _ _)
  have pos : Positive_l a B := fun i t => t.elim (s.positive i) (present i)
  let t : Piece_l b a := ⟨B,_,bound,reserve_union_l s.room s.bounded u,pos⟩
  refine ⟨t,fun _ a => Or.inl a,?_⟩
  change _ ≤ mass_l a (fun i => s.points i ∨ Q i) (s.stop+n)
  rw [mass_union_l a disj]
  have add : mass_l a Q n + mass_l a (First_l D s.stop) n = mass_l a D n := mass_split_l _ _ _ _
  have q := present.le_l (Nat.le_add_left n s.stop)
  have w := s.positive.le_l (Nat.le_add_right s.stop n)
  grind

theoremₛ reserve_limit_l (X : Mask) (g : ∀ k i, X k i → X (k+1) i)
    (u : ∀ k, Reserve_l b (X k)) : Reserve_l b (fun i => ∃ k, X k i) := by
  have grow {i j n} (l : i ≤ j) (v : X i n) : X j n := by
    induction l with
    | refl => exact v
    | step _ ih => exact g _ _ ih
  have pick n : ∃ k, (∃ i, X i n) → X k n := by
    by_cases y : ∃ i, X i n
    · exact y.imp (fun _ v _ => v)
    exact ⟨0,fun t => (y t).elim⟩
  obtain ⟨f,p⟩ := Classical.axiomOfChoice pick
  intro n
  obtain ⟨k,w⟩ := finite_bound_l f (b n)
  exact Nat.le_trans (Nat.add_le_add_left (tally_mono_l
    (fun i l t => grow (Nat.le_of_lt (w i l)) (p i t))) _) (u k n)

theoremₛ Stock_l.available_l (h : Stock_l b a c) (growth : Front_l b)
    (shrink : Shrink_l M) (arch : Arch_l M) (null : Limit_l a 0) (pc : 0 < c) :
    Available_l b a := by
  obtain ⟨δ,pd,v⟩ := shrink c pc
  obtain ⟨s,e⟩ := empty_l growth a
  obtain ⟨step,ok⟩ := Classical.axiomOfChoice (h.step_l shrink null pd v)
  let F : Nat → Piece_l b a := Nat.rec s (fun _ x => step x)
  let X k := (F k).points
  let D i := ∃ k, X k i
  have room : Reserve_l b D := reserve_limit_l X (fun k => (ok (F k)).1) (fun k => (F k).room)
  have pos : Positive_l a D := fun i ⟨k,t⟩ => (F k).positive i t
  refine ⟨D,room,pos,fun t => ?_⟩
  have bound k : total_l (fun _ => δ) k ≤ mass_l a (X k) (F k).stop := by
    induction k with
    | zero => exact Std.le_of_eq e.symm
    | succ k ih =>
      rw [total_l]
      have u : mass_l a (X k) (F k).stop + δ ≤ mass_l a (X (k+1)) (F (k+1)).stop :=
        (ok (F k)).2
      grind
  obtain ⟨k,w⟩ := arch δ pd t
  have le : mass_l a (X k) (F k).stop ≤ mass_l a D (F k).stop := by
    apply total_le_l
    intro i _
    by_cases x : X k i
    · rw [ite_eq_left x,ite_eq_left (show D i from ⟨k,x⟩)]
      exact Std.le_refl _
    rw [ite_eq_right x]
    split
    · exact pos _ ‹_›
    exact Std.le_refl _
  have base := bound k
  exact ⟨_,Std.lt_of_lt_of_le w (Std.le_trans base le)⟩

end YesMetaZFC.SetTheory.Supertasks.Arrival
