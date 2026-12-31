import YesMetaZFC.Model.SetTheory.Multiverse.WindowRecovery

/-! # 窗口能读取的消息与模型标准系统之间的精确对应 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u

/-- 在标准位置读出全部标记。对非标准位置没有单调性要求。 -/
defₛ Schedule_l (N : Structure.{u}) (I : kpair_convention_l.Interpretation N)
    (ν : N.Domain) (h : Nat → N.Domain) : Prop :=
  ∃ g, N.IsSetFunctionFromTo I g ν ν ∧ ∀ n i, Num_d n i → N.PairMember I i (h n) g

defₛ CanRead_l (N : Structure.{u}) (h : Nat → N.Domain) (A : N.Domain)
    (r : Nat → Prop) : Prop := ∃ X, ExactWindows_l N h A X r

defₛ Mask_l (N : Structure.{u}) (h : Nat → N.Domain) (D : N.Domain) (r : Nat → Prop) : Prop :=
  ∀ k y, N.mem y (h k) → (N.mem y D ↔ ∃ i, i < k ∧ r i ∧ h i = y)

variable {N : Structure.{u}} {ν A D X : N.Domain} {h : Nat → N.Domain} {r : Nat → Prop}
  (Z : N.Models ZF) (w : N.IsOmega ν) (I : kpair_convention_l.Interpretation N)
  (inc : Increasing_l N ν h)

include Z w inc in
theoremₛ can_read_mask_l (A : N.Domain) (r : Nat → Prop) :
    CanRead_l N h A r ↔ ∃ D, N.MemberSubset D ν ∧ Mask_l N h D r := by
  constructor
  · rintro ⟨Y,p⟩
    letₛ B := ⟪i ∈ ν | ¬ (i ∈ A ↔ i ∈ Y)⟫
    refine ⟨B,fun i v => ((hB i).mp v).1,fun k y lt => ?_⟩
    exact (hB y).trans ((and_iff_right (w.transitive (ZF.modelsKP Z) _ (inc.1 k) y lt)).trans (p k y lt))
  · rintro ⟨B,_,p⟩
    letₛ Y := ⟪i ∈ ν | ¬ (i ∈ A ↔ i ∈ B)⟫
    refine ⟨Y,fun k y lt => Iff.trans ?_ (p k y lt)⟩
    have yw := w.transitive (ZF.modelsKP Z) _ (inc.1 k) y lt
    by_cases a : N.mem y A <;> simp [hY,yw,a]

include Z w inc I in
theoremₛ schedule_of_endpoint_l (endpt : CanRead_l N h A (fun _ => True)) :
    Schedule_l N I ν h := by
  obtain ⟨B,sub,p⟩ := (can_read_mask_l Z w inc _ _).mp endpt
  obtain ⟨g,fn,read⟩ := enumerate_l Z w I inc sub (by
    intro n i l
    simpa only [true_and] using p n i l)
  refine ⟨g,⟨fn.1,fn.2.1,?_⟩,read⟩
  intro i iw
  obtain ⟨y,yb,t⟩ := fn.2.2 _ iw
  exact ⟨y,sub _ yb,t⟩

include Z w inc in
/-- 仅取新纪录高点。任一非标准下标若在旧窗口里留下额外点，
它就必须严格高于那个窗口的上界，产生矛盾。 -/
theoremₛ Schedule_l.write_l (s : Schedule_l N I ν h) (msg : Mv_ssy_d N r) :
    ∃ D, N.MemberSubset D ν ∧ Mask_l N h D r := by
  obtain ⟨g,fn,read⟩ := s
  obtain ⟨R,trace⟩ := msg
  have kp := ZF.modelsKP Z
  have ord := w.isOrdinal kp
  letₛ B := ⟪y ∈ ν | ∃ i ∈ ν, i ∈ R ∧ ⟨i,y⟩[_] ∈ g ∧
    ∀ j ∈ i, ∃ u ∈ y, ⟨j,u⟩[_] ∈ g⟫ using I
  refine ⟨B,fun i v => ((hB i).mp v).1,?_⟩
  intro k y lt
  constructor
  · intro m
    obtain ⟨_,i,iw,ir,p,high⟩ := (hB _).mp m
    obtain ⟨j,nj⟩ := num_exists_l kp k
    rcases ord.compare_eq_l Z.1 iw (num_mem_l Z.1 w nj) with e | l | l
    · subst i
      have eq := fn.1.2 _ _ _ p (read k _ nj)
      exact (KP.mem_irrefl_d kp _ (eq ▸ lt : N.mem (h k) (h k))).elim
    · obtain ⟨d,nd⟩ := (num_members_l Z.1 nj).mp l
      exact ⟨d.val,d.isLt,(trace _).mp ⟨_,nd,ir⟩,fn.1.2 _ _ _ (read _ _ nd) p⟩
    · obtain ⟨u,uy,q⟩ := high _ l
      have eq := fn.1.2 _ _ _ q (read k _ nj)
      subst u
      exact (KP.mem_irrefl_d kp _ ((ord.mem (inc.1 k)).transitive _ lt _ uy)).elim
  · rintro ⟨d,_,v,rfl⟩
    obtain ⟨i,ni,ir⟩ := (trace d).mpr v
    refine (hB _).mpr ⟨inc.1 d,i,num_mem_l Z.1 w ni,ir,read d _ ni,?_⟩
    intro j ji
    obtain ⟨t,nt⟩ := (num_members_l Z.1 ni).mp ji
    exact ⟨h t.val,inc.2 _ _ t.isLt,read _ _ nt⟩

include Z w in
theoremₛ full_trace_l : Mv_ssy_d N (fun _ => True) := by
  refine ⟨ν,fun n => iff_true_intro ?_⟩
  obtain ⟨i,ni⟩ := num_exists_l (ZF.modelsKP Z) n
  exact ⟨i,ni,num_mem_l Z.1 w ni⟩

include Z w inc I in
/-- 全翻转端点存在，当且仅当标记表能在标准下标上从内部读出。 -/
theoremₛ endpoint_iff_l (A : N.Domain) :
    CanRead_l N h A (fun _ => True) ↔ Schedule_l N I ν h := by
  refine ⟨schedule_of_endpoint_l Z w I inc,fun s => ?_⟩
  exact (can_read_mask_l Z w inc _ _).mpr (s.write_l Z w I inc (full_trace_l Z w))

include Z w inc I in
/-- 在有两个端点的情形下，所有可读消息恰好组成标准系统。 -/
theoremₛ spectrum_l (endpt : CanRead_l N h A (fun _ => True)) (r : Nat → Prop) :
    CanRead_l N h A r ↔ Mv_ssy_d N r := by
  obtain ⟨B,p⟩ := endpt
  refine ⟨fun ⟨_,m⟩ => recover_l Z w I inc p m,fun msg => ?_⟩
  have s := schedule_of_endpoint_l Z w I inc (A := A) ⟨B,p⟩
  exact (can_read_mask_l Z w inc _ _).mpr (s.write_l Z w I inc msg)

include Z w inc I in
/-- 全体消息可读的充要条件，同时记录具体标记的内部读法与标准系统。 -/
theoremₛ complete_iff_l (A : N.Domain) :
    (∀ r, CanRead_l N h A r) ↔ Schedule_l N I ν h ∧ ∀ r, Mv_ssy_d N r := by
  constructor
  · intro all
    exact ⟨schedule_of_endpoint_l Z w I inc (all _),
      fun r => (spectrum_l Z w I inc (all _) r).mp (all r)⟩
  · exact fun ⟨s,all⟩ r => (can_read_mask_l Z w inc _ _).mpr (s.write_l Z w I inc (all r))

include Z w inc in
/-- 非标准模型若具有全翻转行，就必须有一个自然数严格盖过所有标记。 -/
theoremₛ ceiling_l (ns : ¬ Omega_std_d ν) (endpt : CanRead_l N h A (fun _ => True)) :
    ∃ m, N.mem m ν ∧ ∀ n, N.mem (h n) m := by
  obtain ⟨B,_,p⟩ := (can_read_mask_l Z w inc _ _).mp endpt
  have ord := w.isOrdinal (ZF.modelsKP Z)
  apply Classical.byContradiction
  intro no
  have above i (iw : N.mem i ν) : ∃ n, N.mem i (h n) := by
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨i,iw,fun n => ?_⟩
    rcases ord.compare_eq_l Z.1 (inc.1 n) iw with e | l | l
    · exact (miss ⟨n+1,e ▸ inc.2 n (n+1) (Nat.lt_succ_self n)⟩).elim
    · exact l
    · exact (miss ⟨n,l⟩).elim
  have marks : Marks_l N ν h := ⟨inc.1,inc.2,above⟩
  have coded : Coded_l N ν (MarksOn_l h (fun _ => True)) := by
    refine ⟨B,fun i iw => ?_⟩
    obtain ⟨n,l⟩ := above i iw
    refine (p _ _ l).trans ⟨fun ⟨j,_,v,e⟩ => ⟨j,v,e⟩,?_⟩
    rintro ⟨j,v,rfl⟩
    exact ⟨j,marks.lt_l Z w l,v,rfl⟩
  obtain ⟨k,lim⟩ := (marks.coded_iff_l Z w ns _).mp coded
  exact Nat.lt_irrefl k (lim k trivial)

/-- 将 f 的第 i 个位置对应的位嵌回原下标。 -/
defₛ Strict_l (f : Nat → Nat) : Prop := ∀ i j, i < j → f i < f j

theoremₛ Strict_l.high_l {f} (u : Strict_l f) (k : Nat) : k ≤ f k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (u n _ (Nat.lt_succ_self n))

include Z w inc in
theoremₛ mask_point_l (D : N.Domain) (r : Nat → Prop) :
    Mask_l N h D r ↔ ∀ k y, N.mem y (h k) → (N.mem y D ↔ MarksOn_l h r y) := by
  have kp := ZF.modelsKP Z
  have ord := w.isOrdinal kp
  have lower {i k} (p : N.mem (h i) (h k)) : i < k := by
    rcases Nat.lt_trichotomy i k with l | rfl | l
    · exact l
    · exact (KP.mem_irrefl_d kp _ p).elim
    · exact (KP.mem_irrefl_d kp _ ((ord.mem (inc.1 i)).transitive _ (inc.2 _ _ l) _ p)).elim
  have eq k y (l : N.mem y (h k)) :
      (∃ i, i < k ∧ r i ∧ h i = y) ↔ MarksOn_l h r y := by
    refine ⟨fun ⟨n,_,v,e⟩ => ⟨n,v,e⟩,?_⟩
    rintro ⟨n,v,rfl⟩
    exact ⟨n,lower l,v,rfl⟩
  exact ⟨fun p k y l => (p _ _ l).trans (eq _ _ l),fun p k y l => (p _ _ l).trans (eq _ _ l).symm⟩

include Z w inc in
theoremₛ read_stops_l (A : N.Domain) (stop : Stops_l r) : CanRead_l N h A r := by
  obtain ⟨n,bound⟩ := stop
  obtain ⟨B,p⟩ := finite_code_l Z r h n
  apply (can_read_mask_l Z w inc _ _).mpr
  refine ⟨B,?_,(mask_point_l Z w inc _ _).mpr ?_⟩
  · intro i v
    obtain ⟨k,_,_,rfl⟩ := (p _).mp v
    exact inc.1 k
  · intro k y _
    exact (p y).trans ⟨fun ⟨i,_,v,e⟩ => ⟨i,v,e⟩,fun ⟨i,v,e⟩ => ⟨i,bound i v,v,e⟩⟩

include Z w inc in
/-- 换到任意无限子列后，只要在被跳过的原位置写零，窗口保真完全等价。 -/
theoremₛ subsequence_l (A : N.Domain) {f} (u : Strict_l f) (r : Nat → Prop) :
    CanRead_l N h A (MarksOn_l f r) ↔ CanRead_l N (fun i => h (f i)) A r := by
  have sub : Increasing_l N ν (fun i => h (f i)) :=
    ⟨fun i => inc.1 _,fun i j l => inc.2 _ _ (u i j l)⟩
  rw [can_read_mask_l Z w inc,can_read_mask_l Z w sub]
  refine exists_congr fun D => and_congr_right fun _ => ?_
  rw [mask_point_l Z w inc,mask_point_l Z w sub]
  have eq y : MarksOn_l h (MarksOn_l f r) y ↔ MarksOn_l (fun i => h (f i)) r y := by
    constructor
    · rintro ⟨_,⟨k,v,rfl⟩,e⟩
      exact ⟨k,v,e⟩
    · rintro ⟨i,v,e⟩
      exact ⟨_,⟨i,v,rfl⟩,e⟩
  refine ⟨fun p k y lt => (p _ _ lt).trans (eq _),fun p k y lt => ?_⟩
  have l : k < f (k+1) := u.high_l (k+1)
  have above := ((w.isOrdinal (ZF.modelsKP Z)).mem (inc.1 _)).transitive _ (inc.2 _ _ l) _ lt
  exact (p (k+1) _ above).trans (eq _).symm

include Z w inc I in
/-- 任何一条无限可读消息都能充当新的全翻转端点。
在它的支撑上可读的子消息精确等于标准系统按原顺序的拷贝。 -/
theoremₛ sub_spectrum_l {f} (u : Strict_l f)
    (endpt : CanRead_l N h A (MarksOn_l f (fun _ => True))) (r : Nat → Prop) :
    CanRead_l N h A (MarksOn_l f r) ↔ Mv_ssy_d N r := by
  have sub : Increasing_l N ν (fun i => h (f i)) :=
    ⟨fun i => inc.1 _,fun i j l => inc.2 _ _ (u i j l)⟩
  exact (subsequence_l Z w inc A u r).trans
    (spectrum_l Z w I sub ((subsequence_l Z w inc A u _).mp endpt) r)

theoremₛ least_index_l {P : Nat → Prop} (v : ∃ k, P k) :
    ∃ k, P k ∧ ∀ i, P i → k ≤ i := by
  obtain ⟨k,p⟩ := v
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases ex : ∃ i, i < k ∧ P i
    · obtain ⟨i,l,u⟩ := ex
      exact ih i l u
    · exact ⟨k,p,fun i u => Nat.le_of_not_lt (fun l => ex ⟨i,l,u⟩)⟩

theoremₛ list_support_l (many : ¬ Stops_l r) :
    ∃ f, Strict_l f ∧ r = MarksOn_l f (fun _ => True) := by
  have next n : ∃ k, (n ≤ k ∧ r k) ∧ ∀ i, n ≤ i ∧ r i → k ≤ i := by
    apply least_index_l
    apply Classical.byContradiction
    intro miss
    exact many ⟨n,fun i v => Nat.lt_of_not_ge (fun l => miss ⟨i,l,v⟩)⟩
  obtain ⟨pick,spec⟩ := Classical.axiomOfChoice next
  let f : Nat → Nat := Nat.rec (pick 0) (fun _ x => pick (x+1))
  have step k : f k < f (k+1) := (spec (f k+1)).1.1
  have strict : Strict_l f := by
    intro i j l
    induction j with
    | zero => exact (Nat.not_lt_zero _ l).elim
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
      · exact step _
      · exact Nat.lt_trans (ih a) (step _)
  refine ⟨f,strict,funext fun i => propext ⟨?_,?_⟩⟩
  · intro v
    obtain ⟨k,above,least⟩ := least_index_l (P := fun k => i ≤ f k) ⟨i,strict.high_l _⟩
    refine ⟨k,trivial,Nat.le_antisymm ?_ above⟩
    cases k with
    | zero => exact (spec 0).2 _ ⟨Nat.zero_le _,v⟩
    | succ k =>
      have l : f k < i := Nat.lt_of_not_ge (fun e => Nat.not_succ_le_self k (least k e))
      exact (spec (f k+1)).2 _ ⟨l,v⟩
  · rintro ⟨k,_,rfl⟩
    cases k with
    | zero => exact (spec 0).1.2
    | succ k => exact (spec (f k+1)).1.2

include Z w inc I in
/-- 单条消息的完整判据，不要求其他端点存在。 -/
theoremₛ read_iff_l (A : N.Domain) (r : Nat → Prop) :
    CanRead_l N h A r ↔ Stops_l r ∨
      ∃ f, Strict_l f ∧ r = MarksOn_l f (fun _ => True) ∧
        Schedule_l N I ν (fun i => h (f i)) := by
  have link {f} (u : Strict_l f) :
      CanRead_l N h A (MarksOn_l f (fun _ => True)) ↔
        Schedule_l N I ν (fun i => h (f i)) :=
    (subsequence_l Z w inc A u _).trans (endpoint_iff_l Z w I
      ⟨fun i => inc.1 _,fun i j l => inc.2 _ _ (u i j l)⟩ A)
  constructor
  · intro p
    by_cases stop : Stops_l r
    · exact Or.inl stop
    · obtain ⟨f,u,rfl⟩ := list_support_l stop
      exact Or.inr ⟨f,u,rfl,(link u).mp p⟩
  · rintro (stop | ⟨_,u,rfl,s⟩)
    · exact read_stops_l Z w inc _ stop
    · exact (link u).mpr s

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
