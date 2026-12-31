import YesMetaZFC.Model.SetTheory.Multiverse.JointColumns

/-! # 一个初等扩张、同一个标准割、同一个完整型，容纳所有支撑理想

对原模型的可数性和饱和性不作要求。原模型若非标准，每个标记都在
所有旧标准数之上、所有旧非标准数之下。理想与消息均从外部量化。
-/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel Columns
universe u v

abbrev Ideals_l := {J : (Nat → Prop) → Prop // SupportIdeal_l J}

/-- 逐一命名旧元素后，所有标记都实现旧模型的同一个标准割。 -/
defₛ AtCut_l {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain)
    (ω : M.Domain) (h : Nat → N.Domain) : Prop :=
  ∀ i x, M.mem x ω →
    (Std_d x → N.mem (e x) (h i)) ∧ (¬ Std_d x → N.mem (h i) (e x))

/-- 定理的公共结论。所有外部理想均在同一个模型中取到。 -/
structure Universal_l {M : Structure.{u}} {N : Structure.{v}} (ω : M.Domain)
    (e : M.Domain → N.Domain) (h : Ideals_l → Nat → N.Domain) : Prop where
  elementary : Pe_d e
  nat : N.IsOmega (e ω)
  full : ∀ r, Mv_ssy_d N r
  increasing : ∀ J, Increasing_l N (e ω) (h J)
  cut : ∀ J, AtCut_l e ω (h J)
  same : ∀ J K, SameType_l e (h J) (h K)
  read : ∀ J A r, CanRead_l N (h J) A r ↔ J.val r

variable {M : Structure.{u}} (Z : M.Models ZF) {ω : M.Domain} (w : M.IsOmega ω)

include Z w in
private theorem at_cut_l {T : Type} {J : T → (Nat → Prop) → Prop} (js : ∀ t, SupportIdeal_l (J t))
    {U : Filter Nat} {D : Filter (T → Index)}
    (u : U.IsUltrafilter) (tail : ∀ k, U.sets (fun n => k ≤ n))
    (laws : ∀ t, Marginal_l U D t) {p : Nat → M.Domain} (num : ∀ i, Num_d i (p i))
    (t : T) (a : Nat → Nat) :
    AtCut_l (base_l js M D) ω (series_l js D p t a) := by
  let L := family_l js
  intro i x xw
  constructor
  · rintro ⟨j,jx⟩
    apply (L.member_l M D (L.const_l x) _).mpr
    apply ((laws t).law (fun z => M.mem x (p (view_l a z.2 i)))).mpr
    exact (measure_l U).upward (lower_l u tail a (j+1) i) (fun _ l => num_lt_l Z.1 jx (num _) l)
  · intro ns
    apply (L.member_l M D _ (L.const_l x)).mpr
    exact D.upward D.univ_mem fun z _ => ns_above_l (ZF.modelsKP Z) w xw ns ⟨_,num _⟩

include Z w in
/-- 统一实现定理。可选地保留基模型满足的任意一阶理论，例如 ZFC。 -/
theoremₛ universal_l :
    ∃ N : Structure.{u}, N.Models ZF ∧ (∀ T, M.Models T → N.Models T) ∧
      ∃ (e : M.Domain → N.Domain) (h : Ideals_l → Nat → N.Domain), Universal_l ω e h := by
  let js (j : Ideals_l) := j.property
  obtain ⟨U,u,tail⟩ := YesMetaZFC.Logic.FirstOrder.Ultrapower.tail_ultrafilter_l
  obtain ⟨D,v,laws⟩ := joint_filter_l Ideals_l u
  let N := joint_l js M D
  let L := family_l js
  obtain ⟨p,num⟩ := Classical.axiomOfChoice (num_exists_l (ZF.modelsKP Z))
  have inc : Increasing_l M ω p :=
    ⟨fun _ => num_mem_l Z.1 w (num _),fun _ _ l => num_lt_l Z.1 (num _) (num _) l⟩
  let a := select_l (fun _ => False)
  let h (j : Ideals_l) := series_l js D p j a
  refine ⟨N,L.models_l M v Z,fun _ m => L.models_l M v m,base_l js M D,h,
    L.diagonal_l M v Z.1,L.diagonal_omega_l M v Z.1 w,
    joint_full_l js u tail v laws Z w inc ⟨_,fin_ideal_l⟩,
    fun j => joint_rising_l js u tail v laws Z inc j a,
    fun j => at_cut_l Z w js u tail laws num j a,
    fun j k => joint_type_l js p u v laws Z j k a a,?_⟩
  intro j A r
  refine Iff.trans (joint_read_l js u tail v laws Z w inc j (fun _ => False) A r) ?_
  simp only [not_false_eq_true,and_true]

/-- 固定模型、整份旧参数、一个类型与一道割。只允许改变这个类型的实现。 -/
defₛ AtType_l {N : Structure.{v}} (ω : M.Domain) (e : M.Domain → N.Domain)
    (p : Nat → N.Domain) (J : (Nat → Prop) → Prop) : Prop :=
  ∃ h, Increasing_l N (e ω) h ∧ AtCut_l e ω h ∧ SameType_l e h p ∧
    ∀ A r, CanRead_l N h A r ↔ J r

theoremₛ Universal_l.classify_l {N : Structure.{v}} {e : M.Domain → N.Domain}
    {h : Ideals_l → Nat → N.Domain} (W : N.Models ZF) (p : Universal_l ω e h)
    (j : Ideals_l) (J : (Nat → Prop) → Prop) :
    AtType_l ω e (h j) J ↔ SupportIdeal_l J := by
  constructor
  · rintro ⟨g,inc,_,_,eq⟩
    have f : CanRead_l N g (e ω) = J := funext fun r => propext (eq _ r)
    exact f ▸ readable_ideal_l W p.nat inc (e ω) p.full
  · intro hJ
    let i : Ideals_l := ⟨J,hJ⟩
    exact ⟨h i,p.increasing i,p.cut i,p.same i j,p.read i⟩

include Z w in
/-- 固定一个在旧模型上实现标准割的完整型，可读消息族恰好遍历所有理想。
基模型若满足 ZFC，可取仍满足 ZFC 的同一个 N。 -/
theoremₛ spectrum_classification_l :
    ∃ N : Structure.{u}, N.Models ZF ∧ (∀ T, M.Models T → N.Models T) ∧
      ∃ (e : M.Domain → N.Domain) (p : Nat → N.Domain),
        Pe_d e ∧ N.IsOmega (e ω) ∧ (∀ r, Mv_ssy_d N r) ∧ Increasing_l N (e ω) p ∧
        AtCut_l e ω p ∧ ∀ J, AtType_l ω e p J ↔ SupportIdeal_l J := by
  obtain ⟨N,W,pres,e,h,u⟩ := universal_l Z w
  let fin : Ideals_l := ⟨_,fin_ideal_l⟩
  exact ⟨N,W,pres,e,h fin,u.elementary,u.nat,u.full,u.increasing fin,u.cut fin,u.classify_l W fin⟩

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
