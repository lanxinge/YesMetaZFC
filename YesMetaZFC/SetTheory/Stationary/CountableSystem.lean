import YesMetaZFC.SetTheory.Stationary.CountableStageImage
import YesMetaZFC.SetTheory.Stationary.CountableExtension
import YesMetaZFC.SetTheory.Stationary.CountableTransition
import YesMetaZFC.SetTheory.Stationary.CountableStageLimit
import YesMetaZFC.SetTheory.Stationary.CountableRawLimit

section _merged_0_CountableStageQuotient
/-! # 上商中的阶段像是实际低塔商 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 扩张中的低塔投影及成员关系是同一个上商的实际限制。 -/
theorem fe_stage_quotient_l (hZF : M.Models ZF) (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω δ V₀ V W Q P R S : M.Domain} {G : M.Domain → Prop} {A q C L B H : E.Domain}
    (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) δ V₀)
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V₀ Q)
    (upper : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω W P)
    (lowOrder : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
    (low : Generic_d M Q R Q (fun a => M.mem a Q ∧ G a))
    (highOrder : ∀ a b, Entry_d M a b S ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (high : Generic_d M P S P G)
    (trace : ∀ y, E.mem y H ↔ ∃ a, M.mem a Q ∧ G a ∧ e a = y)
    (quot : Fe_quotient_d hZF (G := G) e V A q C L) (stage : Fe_stage_d (e V) A q (e Q) B) :
    ∃ A' q' L', Fe_quotient_d hZF (G := fun a => M.mem a Q ∧ G a) e V A' q' B L' ∧
      (∀ x y, Rd_entry_d x y q' ↔ E.mem x A' ∧ Rd_entry_d x y q) ∧
      ∀ x y, Rd_entry_d x y L' ↔ E.mem x B ∧ E.mem y B ∧ Rd_entry_d x y L := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let J := kp_pair_l (ZF.modelsKP hE)
  let G₀ := fun a => M.mem a Q ∧ G a
  have hH y : E.mem y H ↔ ∃ a, G₀ a ∧ e a = y :=
    (trace y).trans ⟨fun ⟨a,ha,hg,eq⟩ => ⟨a,⟨ha,hg⟩,eq⟩,
      fun ⟨a,⟨ha,hg⟩,eq⟩ => ⟨a,ha,hg,eq⟩⟩
  obtain_dep ⟨A',allowed⟩ := fe_allowed_exists_l hE (e V) (e V) H
  have reps x : E.mem x A' ↔ ∃ r : Ft_rep_m I G₀, Fe_bounded_d hZF V r ∧ e r.graph = x := by
    constructor
    · intro hx
      obtain_dep ⟨r,hr,fr,eq⟩ := fe_allowed_rep_l hZF hE.1 e inj full hH allowed hx
      exact ⟨r,⟨hr,fr⟩,eq⟩
    · rintro ⟨r,hr,rfl⟩
      exact (fe_allowed_read_l hZF.1 hE.1 e inj full hH allowed r.graph).mpr
        ⟨hr.1,r.condition,r.generic,hr.2⟩
  have into : E.MemberSubset A' A := by
    intro x hx
    obtain_dep ⟨r,hr,eq⟩ := (reps x).mp hx
    exact (quot.representatives x).mpr ⟨ct_factor_rep_l hZF r,hr,eq⟩
  obtain_dep ⟨q',rel,restrict⟩ := ZF.exists_restriction hE J q A'
  have image y : E.mem y B ↔ ∃ x, Rd_entry_d x y q' := by
    constructor
    · intro hy
      obtain_dep ⟨r,hr,ha,edge⟩ := (fe_stage_read_l hZF hE.1 e inj full quot stage y).mp hy
      let s : Ft_rep_m I G₀ := ⟨r.condition,r.support,r.union,r.graph,r.function,r.domain,⟨ha,r.generic⟩⟩
      exact ⟨e r.graph,(restrict _ _).mpr ⟨(reps _).mpr ⟨s,hr,rfl⟩,edge⟩⟩
    · rintro ⟨x,hx⟩
      obtain_dep ⟨hxA,edge⟩ := (restrict _ _).mp hx
      obtain ⟨r,hr,rfl⟩ := (reps x).mp hxA
      exact (fe_stage_read_l hZF hE.1 e inj full quot stage y).mpr
        ⟨ct_factor_rep_l hZF r,hr,r.generic.1,edge⟩
  have fn : Fn0_d A' B q' := by
    have fq := fn0_function_l (ZF.modelsKP hE) quot.function
    refine fn0_of_function_l (ZF.modelsKP hE) ⟨⟨rel,fun x y z hy hz => ?_⟩,fun x => ?_,fun x hx => ?_⟩
    · exact fq.1.2 x y z ((restrict x y).mp hy).2 ((restrict x z).mp hz).2
    · constructor
      · intro hx
        obtain_dep ⟨y,_,hy⟩ := fq.2.2 x (into x hx)
        exact ⟨y,(restrict x y).mpr ⟨hx,hy⟩⟩
      · rintro ⟨y,hy⟩
        exact ((restrict x y).mp hy).1
    · obtain_dep ⟨y,_,hy⟩ := fq.2.2 x (into x hx)
      have edge := (restrict x y).mpr ⟨hx,hy⟩
      exact ⟨y,(image y).mpr ⟨x,edge⟩,edge⟩
  let ρ : Env E 1 := ⟨fun _ => L,fun _ => B⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  obtain_dep ⟨L',relation,read⟩ := ZF.exists_setRelationOn_of_denote hE J φ ρ B
  have lr x y : Rd_entry_d x y L' ↔ E.mem x B ∧ E.mem y B ∧ Rd_entry_d x y L := by
    exact (read x y).trans (and_congr_right fun _ => and_congr_right fun _ =>
      readₛ rd_entry0_sat_l hE.1 ((ρ.push x).push y) (.bound 1) .newest (.bound 2))
  refine_pack ⟨A',q',L',⟨reps,fn,image,?_,?_,?_⟩,restrict,lr⟩
  · intro p hp
    obtain_dep ⟨x,y,code⟩ := relation.1 p hp
    obtain_dep ⟨hx,hy,_⟩ := (lr x y).mp ⟨p,code,hp⟩
    exact ⟨x,y,code,hx,hy⟩
  · intro r s x y hr hs rx sy
    let rt := ct_factor_rep_l hZF r
    let st := ct_factor_rep_l hZF s
    have highEq := quot.equality rt st x y hr hs ((restrict _ _).mp rx).2 ((restrict _ _).mp sy).2
    apply highEq.trans
    let k := ct_factor_l hZF lowOrder low highOrder high
    have mon := ct_factor_injective_l hZF lowOrder low highOrder high hω rank carrier upper
    exact (ft_class_eq_l hZF highOrder high rt st).symm.trans
      ((show k (ft_class_l hZF lowOrder low r) = k (ft_class_l hZF lowOrder low s) ↔
          ft_class_l hZF lowOrder low r = ft_class_l hZF lowOrder low s from ⟨fun h => mon h,congrArg k⟩).trans
        (ft_class_eq_l hZF lowOrder low r s))
  · intro r s x y hr hs rx sy
    rw [lr,and_iff_right (fn.bound_l rx).2,and_iff_right (fn.bound_l sy).2]
    refine (quot.membership (ct_factor_rep_l hZF r) (ct_factor_rep_l hZF s) x y hr hs
      ((restrict _ _).mp rx).2 ((restrict _ _).mp sy).2).trans ?_
    exact ct_factor_member_l hZF lowOrder low highOrder high hω rank carrier upper
      (ft_class_l hZF lowOrder low r) (ft_class_l hZF lowOrder low s)

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableStageQuotient

section _merged_1_CountableSystem
/-! # SH14 低塔系统的真实分量实例

实际内部极限使用的每个代表像都有同一个 P 中的真实低泛型、非空载体及低塔商识别。
这里把种子回收、O11 限制和有界商构造接在同一组对象上。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 从实际 Woodin 列生产主条件及原始极限所需背景；保留第一低塔的全部相容性。 -/
theorem sh14_context_l {ω η L o δ V ρ K m W P R : M.Domain}
    (hω : M.IsOmega ω) (fn : M.IsSetFunctionFromTo 𝕀 η ω L)
    (woodin : ∀ i δ, Rd_entry_d i δ η → Woodin_d 𝕀 δ)
    (increasing : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    (empty : ∀ x, ¬ M.mem x o) (edge : Rd_entry_d o δ η) (low : V_d 𝕀 δ V)
    (limitρ : M.IsLimitOrdinal ρ) (rankρ : V_d 𝕀 ρ K) (bound : ∀ i ε, Rd_entry_d i ε η → M.mem ε ρ)
    (limitm : M.IsLimitOrdinal m) (rankm : V_d 𝕀 m W) (below : M.mem ρ m)
    (carrier : Ft_carrier_d 𝕀 ω W P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d (M := M) b c) :
    ∃ U a, M.IsPowerSetOf U K ∧ Ct_cond_d 𝕀 ω W a ∧
      (∀ b, Ct_cond_d 𝕀 ω V b → ∃ c, Ct_cond_d 𝕀 ω W c ∧ Ft_le_d (M := M) c a ∧ Ft_le_d (M := M) c b) ∧
      ∀ G, Generic_d M P R P G → G a → Cr_context_d hZFC ω m W P R a U K η L ρ G := by
  obtain_dep ⟨U,a,power,condition,union,members,compatible⟩ := sh14_condition_l hZFC hω fn woodin increasing
    empty edge low limitρ rankρ bound limitm rankm below
  exact_pack ⟨U,a,power,condition,compatible,fun G generic ga =>
    ⟨hω,rankm,carrier,order,generic,ga,union,(fun X hx => (members X).mp hx),power,fn,woodin,rankρ,bound,below⟩⟩

theorem sh14_stage_quotient_l {ω m V P R a U₀ K η i δ W Q : M.Domain} {G : M.Domain → Prop}
    (hω : M.IsOmega ω) (rank : V_d 𝕀 m V) (carrier : Ft_carrier_d 𝕀 ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M P R P G) (measurable : Measurable_d 𝕀 m)
    (ga : G a) (union : M.IsUnionOf U₀ a) (members : ∀ X, M.mem X a → Sh14_d 𝕀 ω η U₀ X)
    (power : M.IsPowerSetOf U₀ K) (edge : Rd_entry_d i δ η) (hδ : M.mem δ m)
    (limit : M.IsLimitOrdinal δ) (low : V_d 𝕀 δ W) (sub : M.MemberSubset W K)
    (small : Ct_carrier_d 𝕀 ω W Q)
    (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {A q C L U f B : E.Domain} (quot : Fe_quotient_d Z₀ (G := G) e V A q C L) (iso : Wc_iso_d C L U f)
    (stage : Fe_stage_d (e V) A q (e Q) B) :
    (∃ x, E.mem x B) ∧ ∃ S, (∀ p r, Entry_d M p r S ↔ M.mem p Q ∧ M.mem r Q ∧ Ft_le_d (M := M) p r) ∧
      Generic_d M Q S Q (fun p => M.mem p Q ∧ G p) ∧ ∃ H, E.mem H U ∧
        (∀ y, E.mem y H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = y) ∧
        (∀ D, Gset_d (e Q) (e S) (e Q) (e D) H) ∧ ∃ A' q' L',
          Fe_quotient_d Z₀ (G := fun p => M.mem p Q ∧ G p) e V A' q' B L' ∧
          (∀ x y, Rd_entry_d x y q' ↔ E.mem x A' ∧ Rd_entry_d x y q) ∧
          ∀ x y, Rd_entry_d x y L' ↔ E.mem x B ∧ E.mem y B ∧ Rd_entry_d x y L := by
  obtain_dep ⟨Q',S,small',read,_,lowGeneric,_,H,hHU,trace,groundGeneric⟩ :=
    fe_countable_generic_l hZFC hω rank carrier order generic measurable ga union members power edge hδ
      limit low sub hE e inj full quot iso
  have eq := Z₀.1.eq_of_same_members Q' Q (fun p => (small' p).trans (small p).symm)
  subst Q'
  obtain_dep ⟨A',q',L',lowQuot,project,relation⟩ := fe_stage_quotient_l Z₀ hE e inj full hω low small carrier
    read lowGeneric order generic trace quot stage
  refine_pack ⟨?_,S,read,lowGeneric,H,hHU,trace,groundGeneric,A',q',L',lowQuot,project,relation⟩
  obtain_dep ⟨p,hp,gp⟩ := lowGeneric.inhabited
  have limitm := (measurable.regular_l 𝕀 Z₀).isLimitOrdinal
  have hpV := (ZF.v_mono_l 𝕀 Z₀ low rank (measurable.1.1.transitive δ hδ)) p ((small p).mp hp).1.1
  obtain_dep ⟨z,hz⟩ := limitm.2.1
  have hzV := ZF.v_ordinal_mem_l 𝕀 Z₀ rank hz
  have algebra := sc_v_algebra_l hZFC limitm rank
  obtain_dep ⟨s,hsV,pair⟩ := algebra.pair z z hzV hzV
  obtain_dep ⟨g,fn,_⟩ := ZF.exists_constantFunction Z₀ 𝕀 (source := p) ((pair z).mpr (Or.inl rfl))
  obtain_dep ⟨T,hTV,product⟩ := algebra.product p s hpV hsV
  have hgV := v_subset_mem_l 𝕀 rank hTV (fun t ht => (product t).mpr ((fn0_of_function_l (ZF.modelsKP Z₀) fn).1 t ht))
  obtain ⟨Wₚ,up⟩ := KP.exists_union (ZF.modelsKP Z₀) p
  let r : Ft_rep_m 𝕀 G := ⟨p,Wₚ,up,g,fn.1,fn.2.1,gp⟩
  have bounded : Fe_bounded_d Z₀ V r := ⟨hgV,(fn0_of_function_l (ZF.modelsKP Z₀) fn).mono_target_l (v_transitive_l 𝕀 rank s hsV)⟩
  obtain_dep ⟨x,_,ex⟩ := quot.function.2.1 (e g) ((quot.representatives _).mpr ⟨r,bounded,rfl⟩)
  exact ⟨x,(fe_stage_read_l Z₀ hE.1 e inj full quot stage x).mpr ⟨r,bounded,hp,ex⟩⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSystem
