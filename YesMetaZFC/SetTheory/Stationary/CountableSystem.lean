import YesMetaZFC.SetTheory.Stationary.CountableExtension
import YesMetaZFC.SetTheory.Stationary.CountableTransition
import YesMetaZFC.SetTheory.Stationary.CountableStageQuotient
import YesMetaZFC.SetTheory.Stationary.CountableStageLimit
import YesMetaZFC.SetTheory.Stationary.CountableRawLimit

/-! # SH14 低塔系统的真实分量实例

实际内部极限使用的每个代表像都有同一个 P 中的真实低泛型、非空载体及低塔商识别。
这里把种子回收、O11 限制和有界商构造接在同一组对象上。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l hZFC
local notation "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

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
  obtain ⟨U,a,power,condition,union,members,compatible⟩ := sh14_condition_l hZFC hω fn woodin increasing
    empty edge low limitρ rankρ bound limitm rankm below
  exact ⟨U,a,power,condition,compatible,fun G generic ga =>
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
  obtain ⟨Q',S,small',read,_,lowGeneric,_,H,hHU,trace,groundGeneric⟩ :=
    fe_countable_generic_l hZFC hω rank carrier order generic measurable ga union members power edge hδ
      limit low sub hE e inj full quot iso
  have eq := Z₀.1.eq_of_same_members Q' Q (fun p => (small' p).trans (small p).symm)
  subst Q'
  obtain ⟨A',q',L',lowQuot,project,relation⟩ := fe_stage_quotient_l Z₀ hE e inj full hω low small carrier
    read lowGeneric order generic trace quot stage
  refine ⟨?_,S,read,lowGeneric,H,hHU,trace,groundGeneric,A',q',L',lowQuot,project,relation⟩
  obtain ⟨p,hp,gp⟩ := lowGeneric.inhabited
  have limitm := (measurable.regular_l 𝕀 Z₀).isLimitOrdinal
  have hpV := (ZF.v_mono_l 𝕀 Z₀ low rank (measurable.1.1.transitive δ hδ)) p ((small p).mp hp).1.1
  obtain ⟨z,hz⟩ := limitm.2.1
  have hzV := ZF.v_ordinal_mem_l 𝕀 Z₀ rank hz
  have algebra := sc_v_algebra_l hZFC limitm rank
  obtain ⟨s,hsV,pair⟩ := algebra.pair z z hzV hzV
  obtain ⟨g,fn,_⟩ := ZF.exists_constantFunction Z₀ 𝕀 (source := p) ((pair z).mpr (Or.inl rfl))
  obtain ⟨T,hTV,product⟩ := algebra.product p s hpV hsV
  have hgV := v_subset_mem_l 𝕀 rank hTV (fun t ht => (product t).mpr ((fn0_of_function_l (ZF.modelsKP Z₀) fn).1 t ht))
  obtain ⟨Wₚ,up⟩ := KP.exists_union (ZF.modelsKP Z₀) p
  let r : Ft_rep_m 𝕀 G := ⟨p,Wₚ,up,g,fn.1,fn.2.1,gp⟩
  have bounded : Fe_bounded_d Z₀ V r := ⟨hgV,(fn0_of_function_l (ZF.modelsKP Z₀) fn).mono_target_l (v_transitive_l 𝕀 rank s hsV)⟩
  obtain ⟨x,_,ex⟩ := quot.function.2.1 (e g) ((quot.representatives _).mpr ⟨r,bounded,rfl⟩)
  exact ⟨x,(fe_stage_read_l Z₀ hE.1 e inj full quot stage x).mpr ⟨r,bounded,hp,ex⟩⟩

end YesMetaZFC.SetTheory.Stationary
