import YesMetaZFC.Model.SetTheory.Multiverse.SparseTrace

/-! # 在保留一切有界决定的同时安排任意外部消息

设一列外部要求中的每一项，在每个旧掩码附近都由某段有界信息确保。
可以取一条外部共尾标记列，让标记上的每一种外部位串满足全部要求。
证明并不在模型中对外部序列使用替换或选取。
-/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω : M.Domain}

defₛ Near_l (M : Structure.{u}) (ω : M.Domain) (P : (M.Domain → Prop) → Prop) : Prop :=
  ∀ X, ∃ b, M.mem b ω ∧ ∀ y, Agree_l M b (fun i => M.mem i X) y → P y

variable (Z : M.Models ZF) (hw : M.IsOmega ω)

include Z hw in
theoremₛ joint_bound_l {a b} (ha : M.mem a ω) (hb : M.mem b ω) :
    ∃ c, M.mem c ω ∧ M.MemberSubset a c ∧ M.MemberSubset b c := by
  have o := hw.isOrdinal (ZF.modelsKP Z)
  rcases o.compare_eq_l Z.1 ha hb with e | ab | ba
  · subst b
    exact ⟨a,ha,fun _ h => h,fun _ h => h⟩
  · exact ⟨b,hb,(o.mem hb).transitive _ ab,fun _ h => h⟩
  · exact ⟨a,ha,fun _ h => h,(o.mem ha).transitive _ ba⟩

include Z hw in
private theorem list_bound_l (L : List M.Domain) :
    ∃ b, M.mem b ω ∧ ∀ i ∈ L, M.mem i ω → M.mem i b := by
  induction L with
  | nil =>
    obtain ⟨b,_,h⟩ := hw.1.1
    exact ⟨b,h,fun _ x => nomatch x⟩
  | cons a L ih =>
    obtain ⟨b,w,lt⟩ := ih
    by_cases aw : M.mem a ω
    · obtain ⟨d,s,v⟩ := hw.1.2 _ aw
      obtain ⟨c,u,l,r⟩ := joint_bound_l Z hw w v
      refine ⟨c,u,?_⟩
      intro i hi wi
      rcases List.mem_cons.mp hi with rfl | m
      · exact r _ s.predecessor_mem
      · exact l _ (lt _ m wi)
    · refine ⟨b,w,fun i h wi => lt i ((List.mem_cons.mp h).resolve_left ?_) wi⟩
      exact fun eq => aw (eq ▸ wi)

include Z hw in
/-- 旧掩码在给定的有限多个标记上可任意修改。所有修改的见证界可以一起选。 -/
private theorem uniform_l {P} (good : Near_l M ω P) (L : List M.Domain) (X : M.Domain) :
    ∃ b, M.mem b ω ∧ ∀ y : M.Domain → Prop,
      (∀ i, M.mem i b → i ∉ L → (M.mem i X ↔ y i)) → P y := by
  induction L generalizing X with
  | nil =>
    obtain ⟨b,w,get⟩ := good X
    exact ⟨b,w,fun y a => get y (fun i h => a i h (fun k => nomatch k))⟩
  | cons a L ih =>
    letₛ X₀ := ⟪i ∈ X | ¬ (i = a)⟫
    letₛ X₁ := ⟪X ∪ {a}⟫
    obtain ⟨b,w,get⟩ := ih X₀
    obtain ⟨d,t,take⟩ := ih X₁
    obtain ⟨c,u,bc,dc⟩ := joint_bound_l Z hw w t
    refine ⟨c,u,?_⟩
    intro y follows
    by_cases h : y a
    · apply take y
      intro i e n
      rw [hX₁]
      by_cases eq : i = a
      · exact iff_of_true (Or.inr eq) (eq.symm ▸ h)
      exact (or_iff_left eq).trans (follows i (dc _ e) (by simp only [List.mem_cons,eq,n,or_self,not_false_eq_true]))
    · apply get y
      intro i e n
      rw [hX₀]
      by_cases eq : i = a
      · exact iff_of_false (fun p => p.2 eq) (fun q => h (eq ▸ q))
      exact (and_iff_left eq).trans (follows i (bc _ e) (by simp only [List.mem_cons,eq,n,or_self,not_false_eq_true]))

include Z hw in
/-- 从任意指定高度以后开始。每个下标只处理一项要求，但同时处理此前的所有位串。 -/
theoremₛ fusion_l (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (start : M.Domain) (req : Nat → (M.Domain → Prop) → Prop) (good : ∀ n, Near_l M ω (req n)) :
    ∃ h, Marks_l M ω h ∧ (∀ n, M.mem start ω → M.mem start (h n)) ∧
      ∀ r : Nat → Prop, ∀ n, req n (MarksOn_l h r) := by
  obtain ⟨d,onto⟩ := count
  obtain ⟨o,empty,_⟩ := hw.1.1
  have choose (p : Nat × List M.Domain) :
      ∃ b, M.mem b ω ∧ (∀ i ∈ start :: d p.1 :: p.2, M.mem i ω → M.mem i b) ∧
        ∀ y : M.Domain → Prop, (∀ i, M.mem i b → y i → i ∈ p.2) → req p.1 y := by
    obtain ⟨a,aw,cover⟩ := list_bound_l Z hw (start :: d p.1 :: p.2)
    obtain ⟨c,cw,get⟩ := uniform_l Z hw (good p.1) p.2 o
    obtain ⟨b,w,l,r⟩ := joint_bound_l Z hw aw cw
    exact ⟨b,w,fun i h u => l _ (cover i h u),fun y sub =>
      get y (fun i h n => iff_of_false (empty i) (fun m => n (sub i (r _ h) m)))⟩
  obtain ⟨next,ok⟩ := Classical.axiomOfChoice choose
  let history : Nat → List M.Domain := Nat.rec List.nil (fun n L => next (n,L) :: L)
  let h (n : Nat) := next (n,history n)
  have early (i j : Nat) (lt : i < j) : h i ∈ history j := by
    induction j with
    | zero => exact (Nat.not_lt_zero i lt).elim
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | l
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih l)
  have marks : Marks_l M ω h := by
    refine ⟨fun n => (ok (n,history n)).1,fun i j l => ?_,?_⟩
    · exact (ok (j,history j)).2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (early i j l)))
        (ok (i,history i)).1
    · intro b bw
      obtain ⟨n,rfl⟩ := onto b
      exact ⟨n,(ok (n,history n)).2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self) bw⟩
  refine ⟨h,marks,fun n => (ok (n,history n)).2.1 start List.mem_cons_self,?_⟩
  intro r n
  apply (ok (n,history n)).2.2
  rintro _ lt ⟨i,_,rfl⟩
  exact early i n (marks.lt_l Z hw lt)

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
