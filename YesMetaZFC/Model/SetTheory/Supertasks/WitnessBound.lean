import YesMetaZFC.Tactic.Core
import Lean.Elab.Tactic.Omega

/-! # 有限任务统一到无限任务的逐项期限判据

纯标准自然数证明。序列收敛按每个有限前缀最终固定理解。从逐坐标有限
的日程序列中，对每个坐标依次保留无穷多个相同取值，构造聚点。
-/
namespace YesMetaZFC.SetTheory.Supertasks
open Classical
abbrev Plan := Nat → Nat

defₛ Agree_l (k : Nat) (x y : Plan) : Prop := ∀ i, i < k → x i = y i

defₛ Closed_l (C : Plan → Prop) : Prop :=
  ∀ x, (∀ k, ∃ y, C y ∧ Agree_l k y x) → C x

defₛ Often_l (P : Nat → Prop) : Prop := ∀ n, ∃ i, n ≤ i ∧ P i

defₛ Cluster_l (f : Nat → Plan) (x : Plan) : Prop := ∀ k, Often_l (fun i => Agree_l k (f i) x)

defₛ Compact_l (C : Plan → Prop) : Prop :=
  ∀ f : Nat → Plan, (∀ i, C (f i)) → ∃ x, C x ∧ Cluster_l f x

variable {C : Plan → Prop} {P Q : Nat → Prop} {f : Nat → Plan} {x : Plan}

theoremₛ Often_l.mono_l (h : Often_l P) (le : ∀ i, P i → Q i) : Often_l Q := by
  intro n
  obtain ⟨j,l,v⟩ := h n
  exact ⟨j,l,le j v⟩

theoremₛ Often_l.after_l (h : Often_l P) (m : Nat) : Often_l (fun i => P i ∧ m ≤ i) := by
  intro k
  obtain ⟨i,l,v⟩ := h (m+k)
  exact ⟨i,by omega,v,by omega⟩

theoremₛ Often_l.split_l (h : Often_l (fun i => P i ∨ Q i)) : Often_l P ∨ Often_l Q := by
  by_cases b : Often_l P
  · exact Or.inl b
  have lim : ∃ m, ∀ i, m ≤ i → ¬ P i := by
    apply Classical.byContradiction
    intro no
    exact b (fun n => Classical.byContradiction (fun miss =>
      no ⟨n,fun i l v => miss ⟨i,l,v⟩⟩))
  obtain ⟨m,e⟩ := lim
  exact Or.inr ((h.after_l m).mono_l fun i s => s.1.resolve_left (e i s.2))

theoremₛ Often_l.finite_l {p : Nat → Nat → Prop} {k}
    (h : Often_l (fun i => ∃ j, j < k ∧ p j i)) : ∃ j, j < k ∧ Often_l (p j) := by
  induction k with
  | zero =>
    obtain ⟨_,_,_,l,_⟩ := h 0
    exact (Nat.not_lt_zero _ l).elim
  | succ k ih =>
    have a : Often_l (fun i => (∃ j, j < k ∧ p j i) ∨ p k i) := by
      apply h.mono_l
      rintro i ⟨j,l,v⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | s
      · exact Or.inr v
      · exact Or.inl ⟨j,s,v⟩
    rcases a.split_l with left | right
    · obtain ⟨j,l,v⟩ := ih left
      exact ⟨j,Nat.lt_succ_of_lt l,v⟩
    · exact ⟨k,Nat.lt_succ_self _,right⟩

theoremₛ cluster_l (b : Plan) (bound : ∀ n i, f n i < b i) : ∃ x, Cluster_l f x := by
  let R := {P : Nat → Prop // Often_l P}
  let start : R := ⟨fun _ => True,fun n => ⟨n,Nat.le_refl _,trivial⟩⟩
  have one k (A : R) : ∃ j, Often_l (fun i => A.val i ∧ f i k = j) := by
    have h : Often_l (fun i => ∃ j, j < b k ∧ A.val i ∧ f i k = j) :=
      A.property.mono_l (fun i v => ⟨f i k,bound i k,v,rfl⟩)
    obtain ⟨j,_,v⟩ := Often_l.finite_l (p := fun j i => A.val i ∧ f i k = j) h
    exact ⟨j,v⟩
  obtain ⟨s,ok⟩ := Classical.axiomOfChoice (fun k => Classical.axiomOfChoice (one k))
  let next k (A : R) : R := ⟨_,ok k A⟩
  let F : Nat → R := Nat.rec start next
  let y k := s k (F k)
  have same k i (h : (F k).val i) : Agree_l k (f i) y := by
    induction k with
    | zero => exact fun _ l => (Nat.not_lt_zero _ l).elim
    | succ k ih =>
      change (F k).val i ∧ f i k = y k at h
      intro j l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | t
      · exact h.2
      · exact ih h.1 j t
  exact ⟨y,fun k => (F k).property.mono_l (same k)⟩

theoremₛ Closed_l.compact_l (closed : Closed_l C) (b : Plan)
    (bound : ∀ y, C y → ∀ i, y i < b i) : Compact_l C := by
  intro f ok
  obtain ⟨y,h⟩ := cluster_l b (fun n => bound _ (ok n))
  refine ⟨y,closed y ?_,h⟩
  intro k
  obtain ⟨n,_,a⟩ := h k 0
  exact ⟨f n,ok _,a⟩

theoremₛ Closed_l.limit_l (closed : Closed_l C) (cl : Cluster_l f x)
    (ok : ∃ m, ∀ n, m ≤ n → C (f n)) : C x := by
  obtain ⟨m,h⟩ := ok
  apply closed
  intro k
  obtain ⟨n,l,a⟩ := cl k m
  exact ⟨_,h n l,a⟩

/-- 检验每个有限问题时，只要同一项使用同一个上界，就能锁定其中一个
候选见证。这里允许每项各有不同的有限上界。 -/
theoremₛ Closed_l.bounded_l {K : Nat → Plan → Prop} (z : ∀ j, Closed_l (K j)) (b : Nat) :
    Closed_l (fun y => ∃ j, j < b ∧ K j y) := by
  intro y ok
  obtain ⟨f,h⟩ := Classical.axiomOfChoice ok
  have often : Often_l (fun n => ∃ j, j < b ∧ K j (f n)) := fun n => ⟨n,Nat.le_refl _,(h n).1⟩
  obtain ⟨j,l,hit⟩ := Often_l.finite_l (p := fun j i => K j (f i)) often
  refine ⟨j,l,z j y ?_⟩
  intro k
  obtain ⟨n,t,v⟩ := hit k
  exact ⟨_,v,fun i s => (h n).2 _ (Nat.lt_of_lt_of_le s t)⟩

/-- 可使用同一份逐项期限表 b 来通过任意有限阶段。 -/
defₛ Deadlines_l (C : Plan → Prop) (K : Nat → Nat → Plan → Prop) (b : Plan) : Prop :=
  ∀ k, ∃ y, C y ∧ ∀ i, i < k → ∃ j, j < b i ∧ K i j y

theoremₛ Compact_l.finite_l (h : Compact_l C) {P : Nat → Plan → Prop}
    (z : ∀ i, Closed_l (P i)) (ok : ∀ k, ∃ y, C y ∧ ∀ i, i < k → P i y) :
    ∃ y, C y ∧ ∀ i, P i y := by
  obtain ⟨f,good⟩ := Classical.axiomOfChoice ok
  obtain ⟨y,p,cl⟩ := h f (fun i => (good i).1)
  exact ⟨y,p,fun i => (z i).limit_l cl ⟨i+1,fun n l => (good n).2 _ l⟩⟩

/-- 逐项期限判据。对每个固定见证，合格性须由有限前缀的极限保留。 -/
theoremₛ deadline_iff_l (h : Compact_l C) {K : Nat → Nat → Plan → Prop}
    (z : ∀ i j, Closed_l (K i j)) :
    (∃ x, C x ∧ ∀ i, ∃ j, K i j x) ↔ ∃ b, Deadlines_l C K b := by
  constructor
  · rintro ⟨x,c,all⟩
    obtain ⟨f,hit⟩ := Classical.axiomOfChoice all
    exact ⟨fun i => f i+1,fun _ => ⟨x,c,fun i _ => ⟨_,Nat.lt_succ_self _,hit i⟩⟩⟩
  · rintro ⟨b,ok⟩
    obtain ⟨y,p,v⟩ := h.finite_l (fun i => Closed_l.bounded_l (z i) (b i)) ok
    exact ⟨y,p,fun i => (v i).imp fun _ a => a.2⟩

theoremₛ value_closed_l (i x : Nat) : Closed_l (fun y => y i = x) := by
  intro y h
  obtain ⟨f,v,a⟩ := h (i+1)
  exact (a i (Nat.lt_succ_self i)).symm.trans v

/-- 对日程范围的统一版本。 -/
theoremₛ surjection_iff_l (h : Compact_l C) :
    (∃ x, C x ∧ Function.Surjective x) ↔ ∃ b, Deadlines_l C (fun i j x => x j = i) b :=
  deadline_iff_l h (fun i j => value_closed_l j i)

end YesMetaZFC.SetTheory.Supertasks
