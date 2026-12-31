import YesMetaZFC.Model.SetTheory.Supertasks.Lamp
import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # 由有限观察确认成功的可数任务

一份日程是普通自然数列。第 i 项在读了 n 项日程后是否已经完成，
由此前缀决定。完成后不会反悔。各日程坐标都有共同有限界。
-/
namespace YesMetaZFC.SetTheory.Supertasks
open Classical YesMetaZFC.Logic.Arithmetic.NatPairing
universe u

structure Task where
  legal : Plan → Prop
  width : Plan
  closed : Closed_l legal
  bound : ∀ x, legal x → ∀ i, x i < width i
  done : Nat → Nat → Plan → Prop
  initial : ∀ i n x y, Agree_l n x y → (done i n x ↔ done i n y)
  persist : ∀ i n m x, n ≤ m → done i n x → done i m x

namespace Task

variable (T : Task)

defₛ Win_l (x : Plan) : Prop := T.legal x ∧ ∀ i, ∃ n, T.done i n x
defₛ Fits_l (x b : Plan) : Prop := T.legal x ∧ ∀ i, T.done i (b i) x

defₛ Bounded_l (S : Plan → Prop) : Prop :=
  ∃ b, ∀ x, S x → T.Fits_l x b

defₛ Covered_l (S : Plan → Prop) : Prop :=
  ∃ B : Nat → Plan, ∀ x, S x → ∃ j, T.Fits_l x (B j)

defₛ Cone_l (x : Plan) (n : Nat) (y : Plan) : Prop := T.Win_l y ∧ Agree_l n y x

defₛ Core_l (x : Plan) : Prop := T.Win_l x ∧ ∀ n, ¬ T.Covered_l (T.Cone_l x n)

variable {T} {x b : Plan} {S R : Plan → Prop}

theoremₛ Fits_l.win_l (h : T.Fits_l x b) : T.Win_l x := ⟨h.1,fun i => ⟨_,h.2 i⟩⟩

theoremₛ Win_l.fit_l (h : T.Win_l x) : ∃ b, T.Fits_l x b := by
  obtain ⟨t,v⟩ := Classical.axiomOfChoice h.2
  exact ⟨t,h.1,v⟩

theoremₛ done_closed_l (T : Task) (i n : Nat) : Closed_l (T.done i n) := by
  intro x all
  obtain ⟨y,p,h⟩ := all n
  exact (T.initial _ _ _ _ h).mp p

theoremₛ fits_closed_l (T : Task) (b : Plan) : Closed_l (fun x => T.Fits_l x b) := by
  intro x all
  constructor
  · exact T.closed x fun n => (all n).imp fun _ p => ⟨p.1.1,p.2⟩
  · exact fun i => T.done_closed_l i (b i) x fun n => (all n).imp fun _ p => ⟨p.1.2 i,p.2⟩

theoremₛ fits_compact_l (T : Task) (b : Plan) : Compact_l (fun x => T.Fits_l x b) :=
  (T.fits_closed_l b).compact_l T.width (fun _ h => T.bound _ h.1)

/-- 紧的成功日程子族有共同的逐项期限。 -/
theoremₛ bounded_of_compact_l (compact : Compact_l S) (sub : ∀ x, S x → T.Win_l x) :
    T.Bounded_l S := by
  have field i : ∃ k, ∀ x, S x → T.done i k x := by
    apply Classical.byContradiction
    intro none
    have miss k : ∃ x, S x ∧ ¬ T.done i k x := by
      apply Classical.byContradiction
      intro no
      exact none ⟨k,fun x s => Classical.byContradiction (fun h => no ⟨x,s,h⟩)⟩
    obtain ⟨f,fail⟩ := Classical.axiomOfChoice miss
    obtain ⟨y,sy,hit⟩ := compact f (fun n => (fail n).1)
    obtain ⟨k,p⟩ := (sub _ sy).2 i
    obtain ⟨n,l,e⟩ := hit k k
    exact (fail n).2 (T.persist i k n _ l ((T.initial _ _ _ _ e).mpr p))
  obtain ⟨a,h⟩ := Classical.axiomOfChoice field
  exact ⟨a,fun x s => ⟨(sub _ s).1,fun i => h i x s⟩⟩

theoremₛ bounded_iff_closed_l (T : Task) : T.Bounded_l T.Win_l ↔ Closed_l T.Win_l := by
  constructor
  · rintro ⟨a,h⟩
    intro p s
    exact Fits_l.win_l ((T.fits_closed_l a) _ (fun k => (s k).imp fun _ v => ⟨h _ v.1,v.2⟩))
  · exact fun z => bounded_of_compact_l (z.compact_l T.width (fun _ p => T.bound _ p.1)) (fun _ => id)

theoremₛ Bounded_l.covered_l (h : T.Bounded_l S) : T.Covered_l S := by
  obtain ⟨a,p⟩ := h
  exact ⟨fun _ => a,fun x v => ⟨0,p x v⟩⟩

theoremₛ Covered_l.sub_l (h : T.Covered_l R) (le : ∀ x, S x → R x) : T.Covered_l S := by
  obtain ⟨b,p⟩ := h
  exact ⟨b,fun x v => p x (le _ v)⟩

theoremₛ countable_l {F : Nat → Plan → Prop} (h : ∀ n, T.Covered_l (F n)) :
    T.Covered_l (fun x => ∃ i, F i x) := by
  obtain ⟨B,rule⟩ := Classical.axiomOfChoice h
  refine ⟨fun j => B (unpair_l j).1 (unpair_l j).2,?_⟩
  rintro x ⟨i,p⟩
  obtain ⟨k,b⟩ := rule i x p
  exact ⟨pair_l i k,by simpa only [unpair_pair_l] using b⟩

theoremₛ Covered_l.union_l (p : T.Covered_l S) (q : T.Covered_l R) :
    T.Covered_l (fun x => S x ∨ R x) := by
  let F n x := if n = (0 : Nat) then S x else R x
  have h n : T.Covered_l (F n) := by
    by_cases e : n = 0
    · simpa [F,e] using p
    · simpa [F,e] using q
  apply (countable_l h).sub_l
  rintro x (v|v)
  · exact ⟨0,v⟩
  · exact ⟨1,v⟩

theoremₛ empty_cover_l (T : Task) (none : ∀ x, ¬ S x) : T.Covered_l S :=
  ⟨fun _ _ => 0,fun x p => (none x p).elim⟩

theoremₛ covered_iff_fsigma_l (T : Task) : T.Covered_l T.Win_l ↔ FSigma_l T.Win_l := by
  constructor
  · rintro ⟨B,p⟩
    exact ⟨fun i x => T.Fits_l x (B i),fun _ => T.fits_closed_l _,
      fun x => ⟨p x,fun ⟨_,v⟩ => v.win_l⟩⟩
  · rintro ⟨C,c,eq⟩
    have sub i x (p : C i x) := (eq x).mpr ⟨i,p⟩
    have small i : T.Covered_l (C i) :=
      (bounded_of_compact_l ((c i).compact_l T.width
        (fun x v => T.bound x (sub i x v).1)) (sub i)).covered_l
    exact (countable_l small).sub_l fun x => (eq x).mp

/-- 成功集合去掉全部可由可数表覆盖的基本开片以后，剩余部分
在每个相交的基本开片上仍无法由可数表覆盖。 -/
theoremₛ outside_l (T : Task) : T.Covered_l (fun x => T.Win_l x ∧ ¬ T.Core_l x) := by
  let F (i : Nat) (x : Plan) := ∃ n, Yablo.node_l x n = i ∧ T.Win_l x ∧ T.Covered_l (T.Cone_l x n)
  have small i : T.Covered_l (F i) := by
    by_cases yes : ∃ x, F i x
    · obtain ⟨x,n,rfl,_,c⟩ := yes
      apply c.sub_l
      rintro y ⟨m,e,ok,_⟩
      obtain ⟨rfl,a⟩ := Yablo.node_eq_l e
      exact ⟨ok,a⟩
    · exact empty_cover_l _ (fun x p => yes ⟨x,p⟩)
  apply (countable_l small).sub_l
  rintro x ⟨ok,nc⟩
  exact Classical.byContradiction fun miss => nc ⟨ok,fun n c => miss ⟨_,n,rfl,ok,c⟩⟩

theoremₛ core_nonempty_l (large : ¬ T.Covered_l T.Win_l) : ∃ x, T.Core_l x := by
  apply Classical.byContradiction
  intro miss
  exact large (T.outside_l.sub_l (fun y v => ⟨v,fun p => miss ⟨y,p⟩⟩))

theoremₛ Core_l.remainder_l (h : T.Core_l x) (m : Nat) :
    ¬ T.Covered_l (fun y => T.Core_l y ∧ Agree_l m y x) := by
  intro small
  apply h.2 m
  apply (small.union_l T.outside_l).sub_l
  rintro y ⟨win,e⟩
  by_cases c : T.Core_l y
  · exact Or.inl ⟨c,e⟩
  · exact Or.inr ⟨win,c⟩

/-- 核心的每个基本开片都有一项固定任务，可让其首次完成时刻任意晚。 -/
theoremₛ Core_l.delay_l (h : T.Core_l x) (m : Nat) :
    ∃ i, ∀ b, ∃ y, T.Core_l y ∧ Agree_l m y x ∧ ¬ T.done i b y := by
  apply Classical.byContradiction
  intro no
  have find i : ∃ b, ∀ y, T.Core_l y → Agree_l m y x → T.done i b y := by
    apply Classical.byContradiction
    intro fail
    exact no ⟨i,fun b => Classical.byContradiction fun none =>
      fail ⟨b,fun y p e => Classical.byContradiction fun miss => none ⟨y,p,e,miss⟩⟩⟩
  obtain ⟨b,v⟩ := Classical.axiomOfChoice find
  apply h.remainder_l m
  apply Bounded_l.covered_l
  exact ⟨b,fun y p => ⟨p.1.1.1,fun i => v i y p.1 p.2⟩⟩

end Task
end YesMetaZFC.SetTheory.Supertasks
