import YesMetaZFC.Model.SetTheory.Multiverse.WindowSchedule
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 同一张表能否收集各个合法的有限修改 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u

/-- 取一个模型内的有限支撑，制成相对于底行 A 的全部变动表。 -/
theoremₛ table_l {N : SetTheory.Structure.{u}} (z : N.Models ZF)
    (I : kpair_convention_l.Interpretation N) {ν D} (w : N.IsOmega ν)
    (finite : Finite_d I ν D) (A : N.Domain) :
    ∃ F, Finite_d I ν F ∧ ∀ Y, N.mem Y F ↔
      N.MemberSubset Y ν ∧ ∀ i, N.mem i ν → ¬ (N.mem i A ↔ N.mem i Y) → N.mem i D := by
  letₛ P := ⟪𝒫(D)⟫
  letₛ Q := ⟪𝒫(ν)⟫
  letₛ F := ⟪y ∈ Q | ∀ i ∈ ν, ¬ (i ∈ A ↔ i ∈ y) → i ∈ D⟫
  have fp := ZF.finite_power_l z I w finite hP
  refine ⟨F,?_,fun y => (hF y).trans (and_congr_left (fun _ => hQ y))⟩
  obtainₛ g, sur, gr := ⟪x ∈ P ↦ y ∈ F | ∀ i, i ∈ y ↔ (i ∈ ν ∧ ¬ (i ∈ A ↔ i ∈ x))⟫ using I
  case total =>
    intro x _
    letₛ Y := ⟪i ∈ ν | ¬ (i ∈ A ↔ i ∈ x)⟫
    exact ⟨Y,hY⟩
  case bound =>
    intro x Y xp hY
    refine (hF _).mpr ⟨(hQ _).mpr (fun i v => ((hY i).mp v).1),?_⟩
    intro i iw diff
    apply (hP _).mp xp
    apply Classical.byContradiction
    intro no
    apply diff
    simp [hY,iw,no]
  case unique =>
    intro x _ y t p q
    exact z.1.eq_of_same_members y t (fun i => (p i).trans (q i).symm)
  apply ZF.finite_image_l I z w fp sur
  intro y yf
  obtain ⟨yq,rule⟩ := (hF _).mp yf
  letₛ X := ⟪i ∈ ν | ¬ (i ∈ A ↔ i ∈ y)⟫
  have xp := (hP X).mpr (fun i v => rule i ((hX i).mp v).1 ((hX i).mp v).2)
  refine ⟨X,xp,(gr X y).mpr ⟨xp,?_⟩⟩
  intro i
  by_cases iw : N.mem i ν
  · by_cases a : N.mem i A <;> simp [hX,iw,a]
  · simp [iw,show ¬N.mem i y from fun m => iw ((hQ _).mp yq i m)]

theoremₛ pool_l {N : SetTheory.Structure.{u}} (z : N.Models ZF)
    (I : kpair_convention_l.Interpretation N) {ν D} (w : N.IsOmega ν)
    (finite : Finite_d I ν D) (A : N.Domain) {a : Nat → N.Domain}
    (inc : Increasing_l N ν a)
    (d : ∀ k y, N.mem y (a k) → (N.mem y D ↔ ∃ i, i < k ∧ a i = y))
    : ∃ F, Finite_d I ν F ∧
      (∀ r, CanRead_l N a A r → ∃ Y, N.mem Y F ∧ ExactWindows_l N a A Y r) ∧
      (∀ Y, N.mem Y F → N.MemberSubset Y ν ∧ ∃ r, ExactWindows_l N a A Y r) ∧
      (∀ Y, N.mem Y F ↔ N.MemberSubset Y ν ∧
        ∀ i, N.mem i ν → ¬ (N.mem i A ↔ N.mem i Y) → N.mem i D) := by
  obtain ⟨F,fin,rule⟩ := table_l z I w finite A
  have below {k y} (lt : N.mem y (a k)) := w.transitive (ZF.modelsKP z) _ (inc.1 k) y lt
  refine ⟨F,fin,?_,?_,rule⟩
  · intro r can
    obtain ⟨X,_,read⟩ := (can_read_mask_l z w inc A r).mp can
    letₛ Y := ⟪i ∈ ν | ¬ (i ∈ A ↔ (i ∈ D ∧ i ∈ X))⟫
    have diff i (iw : N.mem i ν) :
        (¬ (N.mem i A ↔ N.mem i Y)) ↔ N.mem i D ∧ N.mem i X := by
      by_cases ai : N.mem i A <;> simp [hY,iw,ai]
    refine ⟨Y,(rule _).mpr ⟨fun i t => ((hY i).mp t).1,
      fun i iw t => ((diff _ iw).mp t).1⟩,?_⟩
    intro k y lt
    rw [diff y (below lt), read _ _ lt]
    exact and_iff_right_of_imp (fun ⟨i,l,_,e⟩ => (d _ _ lt).mpr ⟨i,l,e⟩)
  · intro Y yf
    obtain ⟨sub,lim⟩ := (rule _).mp yf
    refine ⟨sub,fun i => ¬ (N.mem (a i) A ↔ N.mem (a i) Y),?_⟩
    intro k y lt
    constructor
    · intro e
      obtain ⟨i,l,rfl⟩ := (d _ _ lt).mp (lim _ (below lt) e)
      exact ⟨i,l,e,rfl⟩
    · rintro ⟨_,_,e,rfl⟩
      exact e


variable {N : Structure.{u}} {ν A F : N.Domain} {h : Nat → N.Domain}
  (Z : N.Models ZF) (w : N.IsOmega ν) (I : kpair_convention_l.Interpretation N)
  (inc : Increasing_l N ν h)

/-- 表中每行都合法，且每个位置都被至少一行改动。各行之间无需有相容条件。 -/
defₛ Hits_l (N : Structure.{u}) (h : Nat → N.Domain) (A F : N.Domain) : Prop :=
  (∀ Y, N.mem Y F → ∃ r, ExactWindows_l N h A Y r) ∧
    ∀ k, ∃ Y, N.mem Y F ∧ ¬ (N.mem (h k) A ↔ N.mem (h k) Y)

include Z w inc in
/-- 对表中的改动取并。即使表本身在模型中无限，结论仍成立。 -/
theoremₛ Hits_l.endpoint_l (p : Hits_l N h A F) : CanRead_l N h A (fun _ => True) := by
  letₛ D := ⟪i ∈ ν | ∃ Y ∈ F, ¬ (i ∈ A ↔ i ∈ Y)⟫
  apply (can_read_mask_l Z w inc _ _).mpr
  refine ⟨D,fun i t => ((hD i).mp t).1,?_⟩
  intro k y lt
  constructor
  · intro m
    obtain ⟨_,Y,f,d⟩ := (hD _).mp m
    obtain ⟨_,row⟩ := p.1 Y f
    obtain ⟨j,l,_,e⟩ := (row _ _ lt).mp d
    exact ⟨j,l,trivial,e⟩
  · rintro ⟨j,_,_,rfl⟩
    exact (hD _).mpr ⟨inc.1 j,p.2 j⟩

include Z w inc I in
/-- 在非标准模型中，一张逐点覆盖的合法表已经足够。它可替换成内部有限表，
这张有限表同时给出标准系统中的每条消息。 -/
theoremₛ pool_of_endpoint_l (ns : ¬ Omega_std_d ν)
    (endpt : CanRead_l N h A (fun _ => True)) :
    ∃ F, Finite_d I ν F ∧ Hits_l N h A F ∧
      ∀ r, (∃ Y, N.mem Y F ∧ ExactWindows_l N h A Y r) ↔ Mv_ssy_d N r := by
  obtain ⟨m,mw,high⟩ := ceiling_l Z w inc ns endpt
  obtain ⟨B,_,read⟩ := (can_read_mask_l Z w inc _ _).mp endpt
  letₛ D := ⟪i ∈ m | i ∈ B⟫
  have fin : Finite_d I ν D :=
    ⟨m,mw,ZF.exists_inclusionInjection Z I (fun i v => ((hD i).mp v).1)⟩
  have exactD k y (lt : N.mem y (h k)) : N.mem y D ↔ ∃ i, i < k ∧ h i = y := by
    have ym := ((w.isOrdinal (ZF.modelsKP Z)).mem mw).transitive _ (high k) _ lt
    simpa only [hD,and_iff_right ym,true_and] using (hD y).trans
      ((and_iff_right ym).trans (read k y lt))
  obtain ⟨T,ft,cover,sound,_⟩ := pool_l Z I w fin A inc exactD
  refine ⟨T,ft,⟨fun Y t => (sound Y t).2,?_⟩,fun r => ?_⟩
  · obtain ⟨Y,t,row⟩ := cover _ endpt
    exact fun k => ⟨Y,t,(row.at_l Z inc k).mpr trivial⟩
  · exact Iff.trans ⟨fun ⟨Y,_,p⟩ => ⟨Y,p⟩,cover r⟩ (spectrum_l Z w I inc endpt r)

include Z w inc I in
theoremₛ hits_iff_l (ns : ¬ Omega_std_d ν) (A : N.Domain) :
    (∃ F, Hits_l N h A F) ↔ Schedule_l N I ν h := by
  refine ⟨fun ⟨_,p⟩ => schedule_of_endpoint_l Z w I inc (p.endpoint_l Z w inc),fun s => ?_⟩
  obtain ⟨T,_,hit,_⟩ := pool_of_endpoint_l Z w I inc ns ((endpoint_iff_l Z w I inc A).mpr s)
  exact ⟨T,hit⟩

include Z w inc I in
/-- 每个标准阶段都有一张内部有限表，表内每一行对所有窗口都合法，
而且它同时实现该阶段上的全部二进制图案。 -/
theoremₛ finite_stage_l (A : N.Domain) (k : Nat) :
    ∃ F, Finite_d I ν F ∧
      (∀ Y, N.mem Y F → ∃ r, Stops_l r ∧ ExactWindows_l N h A Y r) ∧
      ∀ r : Nat → Prop, ∃ Y, N.mem Y F ∧ ExactWindows_l N h A Y (fun i => i < k ∧ r i) := by
  obtain ⟨B,p⟩ := finite_code_l Z (fun _ => True) h k
  simp only [true_and] at p
  have fin : Finite_d I ν B := by
    refine ⟨h k,inc.1 k,ZF.exists_inclusionInjection Z I ?_⟩
    intro i ib
    obtain ⟨j,l,rfl⟩ := (p _).mp ib
    exact inc.2 _ _ l
  obtain ⟨T,ft,law⟩ := table_l Z I w fin A
  have kp := ZF.modelsKP Z
  have distinct {i j} (l : i < j) (e : h i = h j) : False :=
    KP.mem_irrefl_d kp _ (e ▸ inc.2 i j l : N.mem (h j) (h j))
  have lt_of_mem {i j} (v : N.mem (h i) (h j)) : i < j := by
    rcases Nat.lt_trichotomy i j with l | rfl | l
    · exact l
    · exact (KP.mem_irrefl_d kp _ v).elim
    · exact (KP.mem_irrefl_d kp _ (((w.isOrdinal kp).mem (inc.1 i)).transitive _ (inc.2 _ _ l) _ v)).elim
  refine ⟨T,ft,?_,?_⟩
  · intro Y m
    let r i := ¬ (N.mem (h i) A ↔ N.mem (h i) Y)
    have hit y yw v := (p y).mp (((law _).mp m).2 y yw v)
    refine ⟨r,⟨k,?_⟩,?_⟩
    · intro i v
      obtain ⟨j,l,e⟩ := hit _ (inc.1 i) v
      rcases Nat.lt_trichotomy i j with a | rfl | a
      · exact Nat.lt_trans a l
      · exact l
      · exact (distinct a e).elim
    · intro n y l
      constructor
      · intro v
        obtain ⟨j,_,rfl⟩ := hit _ (w.transitive kp _ (inc.1 n) y l) v
        exact ⟨j,lt_of_mem l,v,rfl⟩
      · rintro ⟨j,_,v,rfl⟩
        exact v
  · intro r
    obtain ⟨D,d⟩ := finite_code_l Z r h k
    letₛ Y := ⟪i ∈ ν | ¬ (i ∈ A ↔ i ∈ D)⟫
    have diff i (iw : N.mem i ν) : (¬ (N.mem i A ↔ N.mem i Y)) ↔ N.mem i D := by
      by_cases a : N.mem i A <;> simp [hY,iw,a]
    refine ⟨Y,(law _).mpr ⟨fun i v => ((hY i).mp v).1,?_⟩,?_⟩
    · intro i iw v
      obtain ⟨j,l,_,e⟩ := (d _).mp ((diff i iw).mp v)
      exact (p i).mpr ⟨j,l,e⟩
    · intro n y l
      rw [diff y (w.transitive kp _ (inc.1 n) y l),d]
      constructor
      · rintro ⟨i,a,v,rfl⟩
        exact ⟨i,lt_of_mem l,⟨a,v⟩,rfl⟩
      · rintro ⟨i,_,⟨a,v⟩,e⟩
        exact ⟨i,a,v,e⟩

include Z w in
/-- 对共尾标记，即使去掉表的大小限制，并将覆盖能力削弱到逐点命中，
也不能把所有有限阶段的见证统一到一个合法的内部集合里。 -/
theoremₛ Marks_l.no_pool_l (m : Marks_l N ν h) (ns : ¬ Omega_std_d ν) (A : N.Domain) :
    ¬ ∃ F, Hits_l N h A F := by
  rintro ⟨F,p⟩
  have i : Increasing_l N ν h := ⟨m.inside,m.inc⟩
  obtain ⟨b,bw,high⟩ := ceiling_l Z w i ns (p.endpoint_l Z w i)
  obtain ⟨k,l⟩ := m.high b bw
  have kp := ZF.modelsKP Z
  exact KP.mem_irrefl_d kp _ (((w.isOrdinal kp).mem bw).transitive _ (high k) _ l)

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
