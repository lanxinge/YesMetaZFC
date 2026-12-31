import YesMetaZFC.Model.SetTheory.Multiverse.ExtensionTrace
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal InnerModel Model.Forcing.Internal
universe u v

/-! # 逐个内部有界窗口都有答案，整列却不能同处一个世界

h 只在外部枚举。模型自然数中每个初段只碰到有限多个 h 的点。
如果一个内部集合恰好由其中无穷多个点组成，从该集合内部取得的严格共尾列
将内部 ω 嵌入外部自然数，迫使模型的 ω 标准。
-/
namespace SparseTrace
variable {M : Structure.{u}} {ω : M.Domain} {h : Nat → M.Domain}

/-- 模型能够用自身的一个集合给出这份逐点记录。 -/
defₛ Coded_l (M : Structure.{u}) (ω : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ A, ∀ i, M.mem i ω → (M.mem i A ↔ P i)

defₛ Agree_l (M : Structure.{u}) (b : M.Domain) (x y : M.Domain → Prop) : Prop :=
  ∀ i, M.mem i b → (x i ↔ y i)

/-- 任何一个内部有界窗口都能被模型中的某份记录覆盖。 -/
defₛ Local_l (M : Structure.{u}) (ω : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∀ b, M.mem b ω → ∃ A, ∀ i, M.mem i b → (M.mem i A ↔ P i)

structure Marks_l (M : Structure.{u}) (ω : M.Domain) (h : Nat → M.Domain) : Prop where
  inside : ∀ n, M.mem (h n) ω
  inc : ∀ i j, i < j → M.mem (h i) (h j)
  high : ∀ b, M.mem b ω → ∃ i, M.mem b (h i)

defₛ MarksOn_l {A : Type u} (h : Nat → A) (P : Nat → Prop) (x : A) : Prop :=
  ∃ n, P n ∧ h n = x

defₛ Stops_l (P : Nat → Prop) : Prop := ∃ n, ∀ k, P k → k < n

defₛ Diff_l {A : Type u} (P Q : A → Prop) (i : A) : Prop := ¬(P i ↔ Q i)

defₛ TailEq_l (P Q : Nat → Prop) : Prop := Stops_l (Diff_l P Q)

variable (Z : M.Models ZF) (hw : M.IsOmega ω) (marks : Marks_l M ω h)

include Z hw marks in
theoremₛ Marks_l.lt_l {i j} (ij : M.mem (h i) (h j)) : i < j := by
  have kp := ZF.modelsKP Z
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact lt
  · exact (KP.mem_irrefl_d kp _ ij).elim
  · exact (KP.mem_irrefl_d kp _ (((hw.isOrdinal kp).mem (marks.inside j)).transitive
      (h i) ij _ (marks.inc j i gt))).elim

include Z marks in
theoremₛ Marks_l.inj_l : Function.Injective h := by
  intro i j e
  have irr := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have bad := marks.inc _ _ lt
    rw [e] at bad
    exact (irr _ bad).elim
  · exact eq
  · have bad := marks.inc _ _ gt
    rw [e] at bad
    exact (irr _ bad).elim

include Z in
theoremₛ finite_code_l (P : Nat → Prop) (h : Nat → M.Domain) (n : Nat) :
    ∃ A, ∀ x, M.mem x A ↔ ∃ k, k < n ∧ P k ∧ h k = x := by
  induction n with
  | zero =>
    letₛ A := ⟪∅[M]⟫
    exact ⟨A,fun x => iff_of_false (hA x) (fun ⟨_,l,_⟩ => Nat.not_lt_zero _ l)⟩
  | succ n ih =>
    obtain ⟨A,prev⟩ := ih
    by_cases yn : P n
    · letₛ B := ⟪A ∪ {⌜h n⌝ₛ}⟫
      refine ⟨B,fun x => (hB x).trans ⟨?_,?_⟩⟩
      · rintro (a | rfl)
        · obtain ⟨k,l,p,e⟩ := (prev _).mp a
          exact ⟨k,Nat.lt_succ_of_lt l,p,e⟩
        · exact ⟨n,Nat.lt_succ_self n,yn,rfl⟩
      · rintro ⟨k,l,p,e⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | r
        · exact Or.inr e.symm
        · exact Or.inl ((prev _).mpr ⟨k,r,p,e⟩)
    · refine ⟨A,fun x => (prev x).trans ⟨?_,?_⟩⟩
      · rintro ⟨k,l,p,e⟩
        exact ⟨k,Nat.lt_succ_of_lt l,p,e⟩
      · rintro ⟨k,l,p,e⟩
        exact ⟨k,by have ne : k ≠ n := fun h => yn (h ▸ p); omega,p,e⟩

include Z hw marks in
theoremₛ Marks_l.local_l (P : Nat → Prop) : Local_l M ω (MarksOn_l h P) := by
  intro b bw
  obtain ⟨n,bn⟩ := marks.high b bw
  obtain ⟨A,code⟩ := finite_code_l Z P h n
  refine ⟨A,fun i ib => (code _).trans ⟨fun ⟨k,_,p,e⟩ => ⟨k,p,e⟩,?_⟩⟩
  rintro ⟨k,p,rfl⟩
  exact ⟨k,marks.lt_l Z hw (((hw.isOrdinal (ZF.modelsKP Z)).mem (marks.inside n)).transitive _ bn _ ib),p,rfl⟩

include Z hw marks in
/-- 无穷多处命中会给出从整个内部 ω 到外部 Nat 的严格保序映射。 -/
theoremₛ Marks_l.coded_iff_l (ns : ¬ Omega_std_d ω) (P : Nat → Prop) :
    Coded_l M ω (MarksOn_l h P) ↔ Stops_l P := by
  constructor
  · rintro ⟨A,read⟩
    apply Classical.byContradiction
    intro unbounded
    let kp := ZF.modelsKP Z
    let I := kp_pair_l kp
    have ord := hw.isOrdinal kp
    letₛ D := ⟪i ∈ ω | i ∈ A⟫
    have sub : M.MemberSubset D ω := fun i m => ((hD i).mp m).1
    have cofinal : M.IsCofinalSubset D ω := by
      refine ⟨hw.isLimitOrdinal kp,sub,fun i => ⟨?_,?_⟩⟩
      · intro iw
        obtain ⟨n,en⟩ := marks.high i iw
        apply Classical.byContradiction
        intro no
        apply unbounded
        refine ⟨n+1,fun j pj => ?_⟩
        apply Classical.byContradiction
        intro l
        have lt := marks.inc n j (by omega)
        have mem := (hD _).mpr ⟨marks.inside j,(read _ (marks.inside j)).mpr ⟨j,pj,rfl⟩⟩
        exact no ⟨h j,mem,(ord.mem (marks.inside j)).transitive _ lt i en⟩
      · rintro ⟨y,yd,iy⟩
        exact ord.transitive y (sub y yd) i iy
    obtain ⟨f,fn,inc⟩ := ZF.cc_strict_cofinal_l I Z hw cofinal (ZF.exists_inclusionInjection Z I sub)
    have rank (n : Nat) : ∀ i, M.mem i ω → M.PairMember I i (h n) f → Acc M.mem i := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro i iw e
        constructor
        intro j ji
        have jw := ord.transitive _ iw _ ji
        obtain ⟨y,yd,q⟩ := fn.2.2 j jw
        obtain ⟨l,_,rfl⟩ := (read _ (sub y yd)).mp ((hD y).mp yd).2
        exact ih l (marks.lt_l Z hw (inc.2.1.2 j jw i iw ji _ _ q e)) j jw q
    apply ns
    intro i iw
    obtain ⟨y,yd,e⟩ := fn.2.2 i iw
    obtain ⟨n,_,rfl⟩ := (read _ (sub y yd)).mp ((hD y).mp yd).2
    exact std_of_acc_l kp hw (rank n _ iw e) iw
  · rintro ⟨n,bound⟩
    obtain ⟨A,code⟩ := finite_code_l Z P h n
    exact ⟨A,fun i _ => (code _).trans ⟨fun ⟨k,_,p,e⟩ => ⟨k,p,e⟩,
      fun ⟨k,p,e⟩ => ⟨k,bound k p,p,e⟩⟩⟩

/-- 外部换位掩码。不能预设它是一份内部集合。 -/
defₛ Twist_l {A : Type u} (h : Nat → A) (x : A → Prop) (r : Nat → Prop) : A → Prop :=
  Diff_l x (MarksOn_l h r)

include Z hw marks in
theoremₛ Marks_l.twist_local_l {x} (loc : Local_l M ω x) (r : Nat → Prop) :
    Local_l M ω (Twist_l h x r) := by
  intro b bw
  obtain ⟨X,rx⟩ := loc b bw
  obtain ⟨D,rd⟩ := marks.local_l Z hw r b bw
  letₛ Y := ⟪i ∈ b | ¬(i ∈ X ↔ i ∈ D)⟫
  refine ⟨Y,fun i ib => (hY i).trans ?_⟩
  rw [and_iff_right ib,rx i ib,rd i ib]
  rfl

private theorem flip_eq_l (a b : Prop) : (¬(a ↔ ¬(a ↔ b))) ↔ b := by
  by_cases h : a <;> simp [h]

include Z marks in
theoremₛ Marks_l.diff_l (x : M.Domain → Prop) (r t : Nat → Prop) (i : M.Domain) :
    Diff_l (Twist_l h x r) (Twist_l h x t) i ↔ MarksOn_l h (Diff_l r t) i := by
  by_cases y : ∃ n, h n = i
  · obtain ⟨n,rfl⟩ := y
    have read (p : Nat → Prop) : MarksOn_l h p (h n) ↔ p n := by
      exact ⟨fun ⟨k,q,e⟩ => marks.inj_l Z e ▸ q,fun q => ⟨n,q,rfl⟩⟩
    unfold Twist_l Diff_l
    rw [read,read,read]
    by_cases v : x (h n) <;> by_cases z : r n <;> simp [v,z]
  · have off (p : Nat → Prop) : ¬ MarksOn_l h p i := fun ⟨n,_,e⟩ => y ⟨n,e⟩
    simp only [Twist_l,Diff_l,off,iff_self,not_true_eq_false]

/-- e 只用来标识两个自然数序。对目标模型其余对象不作统一命名。 -/
defₛ Realized_l {M : Structure.{u}} {N : Structure.{v}}
    (ω : M.Domain) (e : M.Domain → N.Domain) (x : M.Domain → Prop) : Prop :=
  ∃ A, ∀ i, M.mem i ω → (N.mem (e i) A ↔ x i)

variable {N : Structure.{v}} {ν : N.Domain} (W : N.Models ZF)
  (hn : N.IsOmega ν) (e : M.Domain → N.Domain)
  (mem : ∀ x y, M.mem x ω → M.mem y ω → (N.mem (e x) (e y) ↔ M.mem x y))
  (onto : ∀ y, N.mem y ν ↔ ∃ x, M.mem x ω ∧ e x = y)

include Z hw marks W hn mem onto in
theoremₛ Marks_l.transferred_l (ns : ¬ Omega_std_d ω) (r : Nat → Prop) :
    Realized_l (N := N) ω e (MarksOn_l h r) ↔ Stops_l r := by
  have image i w := (onto (e i)).mpr ⟨i,w,rfl⟩
  have nonstd : ¬ Omega_std_d ν := by
    intro std
    apply ns
    intro x xw
    obtain ⟨k,num⟩ := std _ (image _ xw)
    have back (i : M.Domain) (a : M.mem i ω) (acc : Acc N.mem (e i)) : Acc M.mem i := by
      generalize eq : e i = y at acc
      induction acc generalizing i with
      | intro y _ ih =>
        subst y
        constructor
        intro j ji
        have b := hw.transitive (ZF.modelsKP Z) i a j ji
        exact ih (e j) ((mem _ _ b a).mpr ji) j b rfl
    exact std_of_acc_l (ZF.modelsKP Z) hw (back x xw (num_acc_l num)) xw
  have lift : Marks_l N ν (e ∘ h) := by
    refine ⟨fun n => image _ (marks.inside n),fun i j l =>
      (mem _ _ (marks.inside i) (marks.inside j)).mpr (marks.inc i j l),?_⟩
    intro y yv
    obtain ⟨x,xw,rfl⟩ := (onto _).mp yv
    obtain ⟨n,u⟩ := marks.high _ xw
    exact ⟨n,(mem _ _ xw (marks.inside n)).mpr u⟩
  have same i (iw : M.mem i ω) : MarksOn_l (e ∘ h) r (e i) ↔ MarksOn_l h r i := by
    refine ⟨?_,fun ⟨n,t,x⟩ => ⟨n,t,congrArg e x⟩⟩
    rintro ⟨n,t,x⟩
    refine ⟨n,t,?_⟩
    change e (h n) = e i at x
    have ord := hw.isOrdinal (ZF.modelsKP Z)
    have irr := KP.mem_irrefl_d (ZF.modelsKP W)
    rcases ord.compare_eq_l Z.1 (marks.inside n) iw with eq | lt | gt
    · exact eq
    · have bad := (mem _ _ (marks.inside n) iw).mpr lt
      rw [x] at bad
      exact (irr _ bad).elim
    · have bad := (mem _ _ iw (marks.inside n)).mpr gt
      rw [x] at bad
      exact (irr _ bad).elim
  rw [← lift.coded_iff_l W hn nonstd]
  constructor
  · rintro ⟨A,a⟩
    refine ⟨A,fun y hy => ?_⟩
    obtain ⟨x,xw,rfl⟩ := (onto _).mp hy
    exact (a x xw).trans (same x xw).symm
  · rintro ⟨A,a⟩
    exact ⟨A,fun x xw => (a _ (image _ xw)).trans (same x xw)⟩

include W onto in
theoremₛ Realized_l.diff_l {x y : M.Domain → Prop}
    (a : Realized_l (N := N) ω e x) (b : Realized_l (N := N) ω e y) :
    Realized_l (N := N) ω e (Diff_l x y) := by
  obtain ⟨X,rx⟩ := a
  obtain ⟨Y,ry⟩ := b
  letₛ D := ⟪i ∈ ν | ¬(i ∈ X ↔ i ∈ Y)⟫
  refine ⟨D,fun i iw => (hD (e i)).trans ?_⟩
  rw [and_iff_right ((onto _).mpr ⟨i,iw,rfl⟩),rx i iw,ry i iw]
  rfl

include Z hw marks W hn mem onto in
/-- 只要同一目标世界已经读到第一份记录，第二份也能读到的充要条件是
两段外部消息从某个标准下标起一致。 -/
theoremₛ Marks_l.coexist_iff_l (ns : ¬ Omega_std_d ω) {x r}
    (a : Realized_l (N := N) ω e (Twist_l h x r)) (t : Nat → Prop) :
    Realized_l (N := N) ω e (Twist_l h x t) ↔ TailEq_l r t := by
  have test : Realized_l (N := N) ω e (Diff_l (Twist_l h x r) (Twist_l h x t)) ↔ TailEq_l r t := by
    rw [show Diff_l (Twist_l h x r) (Twist_l h x t) = MarksOn_l h (Diff_l r t) from
      funext fun i => propext (marks.diff_l Z x r t i)]
    exact marks.transferred_l Z hw W hn e mem onto ns _
  constructor
  · exact fun b => test.mp (a.diff_l W e onto b)
  · intro eq
    have h := a.diff_l W e onto (test.mpr eq)
    simpa only [show ∀ p q : M.Domain → Prop, Diff_l p (Diff_l p q) = q from
      fun p q => funext fun i => propext (flip_eq_l (p i) (q i))] using h

/-- 每一个外部位都在无界多个标记上重复，消除有限误差。 -/
noncomputable def repeat_l (r : Nat → Prop) (n : Nat) : Prop :=
  r (YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.fst_l n)

theoremₛ repeat_iff_l (r t : Nat → Prop) :
    TailEq_l (repeat_l r) (repeat_l t) ↔ r = t := by
  constructor
  · rintro ⟨n,stop⟩
    funext i
    apply propext
    apply Classical.byContradiction
    intro no
    let j := YesMetaZFC.Logic.Arithmetic.NatPairing.pair_l i n
    have lt := stop j (by
      simpa only [Diff_l,repeat_l,j,YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.fst_pair_l] using no)
    have w : n ≤ j := by
      unfold j YesMetaZFC.Logic.Arithmetic.NatPairing.pair_l
      split
      · have := Nat.le_mul_of_pos_right n (m := n) (by omega)
        omega
      · omega
    exact Nat.not_lt_of_le w lt
  · rintro rfl
    exact ⟨0,fun _ p => (p Iff.rfl).elim⟩

include Z hw marks W hn mem onto in
/-- 外部位串的相等，等价于重复编码的两份记录可以共同出现。 -/
theoremₛ Marks_l.repeat_rigid_l (ns : ¬ Omega_std_d ω) {x r}
    (a : Realized_l (N := N) ω e (Twist_l h x (repeat_l r))) (t : Nat → Prop) :
    Realized_l (N := N) ω e (Twist_l h x (repeat_l t)) ↔ r = t :=
  (marks.coexist_iff_l Z hw W hn e mem onto ns a (repeat_l t)).trans (repeat_iff_l r t)

include Z hw marks in
/-- 给定一份编码，无论第二条消息怎样，任意一个内部有界窗口
都能由同一世界的一份记录准确满足，未使用第二条消息有内部编码的假设。 -/
theoremₛ Marks_l.local_change_l {x} (a : Coded_l M ω x) (r : Nat → Prop) :
    Local_l M ω (Twist_l h x r) := by
  apply marks.twist_local_l Z hw _ r
  obtain ⟨A,read⟩ := a
  exact fun b bw => ⟨A,fun i ib => read _ (hw.transitive (ZF.modelsKP Z) b bw i ib)⟩

/-- 第零个消息位固定为真，保证每个消息都迫使无穷多个标记出现。 -/
defₛ Signal_l (r : Nat → Prop) : Nat → Prop
  | 0 => True
  | n+1 => r n

defₛ Blocked_l (M : Structure.{u}) (b P : M.Domain) (h : Nat → M.Domain)
    (r : Nat → Prop) (i : M.Domain) : Prop :=
  (M.mem i b ∧ M.mem i P) ∨ MarksOn_l h (repeat_l (Signal_l r)) i

private theorem repeat_on_l (r : Nat → Prop) : ¬ Stops_l (repeat_l (Signal_l r)) := by
  intro fin
  have eq : TailEq_l (repeat_l (Signal_l r)) (repeat_l (fun _ => False)) := by
    obtain ⟨m,h⟩ := fin
    refine ⟨m,fun k a => h k ?_⟩
    exact Classical.byContradiction fun no => a (iff_of_false no id)
  have same := (repeat_iff_l _ _).mp eq
  have enabled : Signal_l r 0 := True.intro
  rw [same] at enabled
  exact enabled

variable {b : M.Domain} (bw : M.mem b ω) (above : ∀ j, M.mem b (h j))

include Z hw marks bw above in
theoremₛ Marks_l.blocked_local_l (P : M.Domain) (r : Nat → Prop) :
    Agree_l M b (Blocked_l M b P h r) (fun i => M.mem i P) ∧
      Local_l M ω (Blocked_l M b P h r) := by
  constructor
  · intro i ib
    have none : ¬ MarksOn_l h (repeat_l (Signal_l r)) i := by
      rintro ⟨j,_,rfl⟩
      exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (((hw.isOrdinal (ZF.modelsKP Z)).mem bw).transitive _ ib _ (above j))
    simp [Blocked_l,ib,none]
  · intro d dw
    obtain ⟨A,val⟩ := marks.local_l Z hw (repeat_l (Signal_l r)) d dw
    letₛ X := ⟪i ∈ d | (i ∈ b ∧ i ∈ P) ∨ i ∈ A⟫
    refine ⟨X,fun i m => (hX i).trans ?_⟩
    rw [and_iff_right m,val i m]
    rfl

include Z hw marks bw above W hn mem onto in
theoremₛ Marks_l.blocked_l (ns : ¬ Omega_std_d ω) (P : M.Domain) (r : Nat → Prop) :
    ¬ Realized_l (N := N) ω e (Blocked_l M b P h r) := by
  rintro ⟨A,read⟩
  let eb := e b
  letₛ X := ⟪i ∈ A | eb ∈ i⟫ via W
  apply repeat_on_l r
  apply (marks.transferred_l Z hw W hn e mem onto ns _).mp
  refine ⟨X,fun i iw => (hX _).trans ?_⟩
  change (N.mem (e i) A ∧ N.mem (e b) (e i)) ↔ _
  rw [read i iw,mem _ _ bw iw]
  constructor
  · rintro ⟨(⟨ib,_⟩ | yes),bi⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (((hw.isOrdinal (ZF.modelsKP Z)).mem bw).transitive _ ib _ bi)).elim
    · exact yes
  · rintro ⟨j,m,rfl⟩
    exact ⟨Or.inr ⟨j,m,rfl⟩,above j⟩

include Z hw marks bw above in
theoremₛ Marks_l.blocked_inj_l (P : M.Domain) (r t : Nat → Prop)
    (same : Agree_l M ω (Blocked_l M b P h r) (Blocked_l M b P h t)) : r = t := by
  have turn (q : Nat → Prop) (j : Nat) :
      Blocked_l M b P h q (h j) ↔ repeat_l (Signal_l q) j := by
    constructor
    · rintro (⟨jb,_⟩ | ⟨k,m,g⟩)
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) b
          (((hw.isOrdinal (ZF.modelsKP Z)).mem bw).transitive _ jb _ (above j))).elim
      · exact marks.inj_l Z g ▸ m
    · exact fun yes => Or.inr ⟨j,yes,rfl⟩
  funext n
  let j := YesMetaZFC.Logic.Arithmetic.NatPairing.pair_l (n+1) 0
  have hq := (turn r j).symm.trans ((same _ (marks.inside j)).trans (turn t j))
  exact propext (by
    simpa only [repeat_l,j,YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.fst_pair_l,Signal_l] using hq)

end SparseTrace
end YesMetaZFC.SetTheory.Multiverse
