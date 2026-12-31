import YesMetaZFC.Model.SetTheory.Multiverse.WindowSchedule

/-! # 可读消息的代数结构及标准系统充满时的必要条件 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u

/-- 外部自然数上包含有限集的理想。允许全幂集，便于同时处理可全读的端点。 -/
structure SupportIdeal_l (J : (Nat → Prop) → Prop) : Prop where
  single : ∀ k, J (fun i => i = k)
  lower : ∀ {r s}, (∀ i, r i → s i) → J s → J r
  join : ∀ {r s}, J r → J s → J (fun i => r i ∨ s i)

variable {J : (Nat → Prop) → Prop}

theoremₛ SupportIdeal_l.empty_l (ideal : SupportIdeal_l J) : J (fun _ => False) :=
  ideal.lower (fun _ h => h.elim) (ideal.single 0)

theoremₛ SupportIdeal_l.finite_l (ideal : SupportIdeal_l J) {r} (stop : Stops_l r) : J r := by
  obtain ⟨k,lim⟩ := stop
  have init (n : Nat) : J (fun i => i < n) := by
    induction n with
    | zero => exact ideal.lower (fun _ h => Nat.not_lt_zero _ h) ideal.empty_l
    | succ n ih =>
      exact ideal.lower (fun i p => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p)).symm)
        (ideal.join ih (ideal.single n))
  exact ideal.lower lim (init k)

theoremₛ fin_ideal_l : SupportIdeal_l Stops_l := by
  constructor
  · exact fun k => ⟨k+1,fun i e => e ▸ Nat.lt_succ_self k⟩
  · exact fun h ⟨m,b⟩ => ⟨m,fun i p => b i (h i p)⟩
  · rintro r s ⟨m,b⟩ ⟨n,c⟩
    exact ⟨max m n,fun i a => a.elim (fun p => Nat.lt_of_lt_of_le (b i p) (Nat.le_max_left _ _))
      (fun p => Nat.lt_of_lt_of_le (c i p) (Nat.le_max_right _ _))⟩

variable {N : Structure.{u}} {ν A : N.Domain} {h : Nat → N.Domain}
  {r s : Nat → Prop} (Z : N.Models ZF) (w : N.IsOmega ν) (inc : Increasing_l N ν h)

include Z inc in
theoremₛ Increasing_l.injective_l : Function.Injective h := by
  intro i j eq
  have irr := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases Nat.lt_trichotomy i j with l | same | l
  · exact (irr _ (eq ▸ inc.2 i j l : N.mem (h j) (h j))).elim
  · exact same
  · exact (irr _ (eq ▸ inc.2 j i l : N.mem (h j) (h j))).elim

include Z w inc in
theoremₛ CanRead_l.translate_l (p : CanRead_l N h A r) (B : N.Domain) : CanRead_l N h B r :=
  (can_read_mask_l Z w inc B r).mpr ((can_read_mask_l Z w inc A r).mp p)

include Z w inc in
theoremₛ CanRead_l.union_l (p : CanRead_l N h A r) (q : CanRead_l N h A s) :
    CanRead_l N h A (fun i => r i ∨ s i) := by
  obtain ⟨X,_,x⟩ := (can_read_mask_l Z w inc _ _).mp p
  obtain ⟨Y,_,y⟩ := (can_read_mask_l Z w inc _ _).mp q
  letₛ D := ⟪i ∈ ν | i ∈ X ∨ i ∈ Y⟫
  apply (can_read_mask_l Z w inc _ _).mpr
  refine ⟨D,fun _ m => ((hD _).mp m).1,?_⟩
  intro k d l
  rw [hD,and_iff_right (w.transitive (ZF.modelsKP Z) _ (inc.1 k) _ l),x _ _ l,y _ _ l]
  constructor
  · rintro (⟨i,a,t,e⟩ | ⟨i,a,t,e⟩)
    · exact ⟨i,a,Or.inl t,e⟩
    · exact ⟨i,a,Or.inr t,e⟩
  · rintro ⟨i,a,t|t,e⟩
    · exact Or.inl ⟨i,a,t,e⟩
    · exact Or.inr ⟨i,a,t,e⟩

include Z w inc in
theoremₛ CanRead_l.subtract_l (p : CanRead_l N h A r) (q : CanRead_l N h A s) :
    CanRead_l N h A (fun i => r i ∧ ¬ s i) := by
  obtain ⟨X,_,x⟩ := (can_read_mask_l Z w inc _ _).mp p
  obtain ⟨Y,_,y⟩ := (can_read_mask_l Z w inc _ _).mp q
  letₛ D := ⟪i ∈ ν | i ∈ X ∧ ¬ i ∈ Y⟫
  apply (can_read_mask_l Z w inc _ _).mpr
  refine ⟨D,fun _ m => ((hD _).mp m).1,?_⟩
  intro k d l
  rw [hD,and_iff_right (w.transitive (ZF.modelsKP Z) _ (inc.1 k) _ l),x _ _ l,y _ _ l]
  constructor
  · rintro ⟨⟨i,a,t,e⟩,no⟩
    exact ⟨i,a,⟨t,fun u => no ⟨i,a,u,e⟩⟩,e⟩
  · rintro ⟨i,a,⟨t,u⟩,rfl⟩
    exact ⟨⟨i,a,t,rfl⟩,fun ⟨j,_,v,e⟩ => u (inc.injective_l Z e ▸ v)⟩

include Z w inc in
theoremₛ CanRead_l.inter_l (p : CanRead_l N h A r) (q : CanRead_l N h A s) :
    CanRead_l N h A (fun i => r i ∧ s i) := by
  have eq : (fun i => r i ∧ ¬ (r i ∧ ¬ s i)) = fun i => r i ∧ s i := by
    funext i
    by_cases a : r i <;> simp [a]
  exact eq ▸ p.subtract_l Z w inc (p.subtract_l Z w inc q)

include Z w inc in
/-- 标准系统全满时，每条可读消息的任意子集都能定位。 -/
theoremₛ readable_ideal_l (A : N.Domain) (full : ∀ x, Mv_ssy_d N x) :
    SupportIdeal_l (CanRead_l N h A) := by
  constructor
  · exact fun k => read_stops_l Z w inc A (fin_ideal_l.single k)
  · intro p q sub read
    by_cases finite : Stops_l q
    · exact read_stops_l Z w inc A (fin_ideal_l.lower sub finite)
    obtain ⟨f,u,rfl⟩ := list_support_l finite
    have e : MarksOn_l f (fun i => p (f i)) = p := by
      funext i
      apply propext
      constructor
      · rintro ⟨j,v,rfl⟩
        exact v
      · intro v
        obtain ⟨j,_,rfl⟩ := sub i v
        exact ⟨j,v,rfl⟩
    exact e ▸ (sub_spectrum_l Z w (kp_pair_l (ZF.modelsKP Z)) inc u read _).mpr (full _)
  · exact fun p q => p.union_l Z w inc q

include Z w inc in
/-- 完整的理想判据。标准系统没有全满时，任何真能读到无限支撑的列
都必然缺少某个可读消息的子消息。 -/
theoremₛ readable_ideal_iff_l (A : N.Domain) :
    SupportIdeal_l (CanRead_l N h A) ↔
      (∀ x, Mv_ssy_d N x) ∨ (∀ r, CanRead_l N h A r ↔ Stops_l r) := by
  constructor
  · intro ideal
    by_cases yes : ∃ r, CanRead_l N h A r ∧ ¬ Stops_l r
    · obtain ⟨p,read,inf⟩ := yes
      obtain ⟨f,u,rfl⟩ := list_support_l inf
      refine Or.inl fun r => (sub_spectrum_l Z w (kp_pair_l (ZF.modelsKP Z)) inc u read r).mp ?_
      exact ideal.lower (fun _ ⟨i,_,e⟩ => ⟨i,trivial,e⟩) read
    · exact Or.inr fun r => ⟨fun read => Classical.byContradiction (fun no => yes ⟨r,read,no⟩),
        read_stops_l Z w inc A⟩
  · rintro (all | finite)
    · exact readable_ideal_l Z w inc A all
    · exact (show CanRead_l N h A = Stops_l from funext fun r => propext (finite r)) ▸ fin_ideal_l

include Z w inc in
/-- 每两个相邻标记之间都是合法差集的禁区。 -/
theoremₛ Mask_l.gap_l {D} (m : Mask_l N h D r) {i y}
    (low : N.mem (h i) y) (high : N.mem y (h (i+1))) : ¬ N.mem y D := by
  intro bad
  obtain ⟨k,l,_,eq⟩ := (m (i+1) _ high).mp bad
  have kp := ZF.modelsKP Z
  have strict : N.mem (h k) y := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | lt
    · exact low
    · exact ((w.isOrdinal kp).mem (w.transitive kp _ (inc.1 (i+1)) _ high)).transitive _
        low _ (inc.2 _ _ lt)
  exact KP.mem_irrefl_d kp _ (eq ▸ strict : N.mem y y)

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
