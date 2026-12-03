import YesMetaZFC.SetTheory.Stationary.CountableRawLimit
import YesMetaZFC.SetTheory.Stationary.FullExtensionCorrespondence

/-! # 原始直极限的低塔有界代表

先在原低塔内反射“属于 Vₘ 的常值像”，再在那里改写代表。
条件仍属于原低塔，正则性把改写后的整张图收入 Vₘ。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

/-- 直极限中的常值像由上方因子唯一识别。 -/
def Cr_image_d (x : M.Domain) (p : (N).Domain) : Prop :=
  Ft_image_d Z h.order h.generic x ((k) p)

theorem cr_image_total_l (x : M.Domain) : ∃ p, Cr_image_d hZFC h x p := by
  obtain ⟨o,_,ho⟩ := h.omega.1.1
  obtain ⟨s,_⟩ := h.stage_l hZFC o ho
  let g := h.low_generic_l hZFC s
  obtain ⟨p,image⟩ := ft_image_total_l Z s.order g x
  refine ⟨cr_stage_map_l hZFC h s p,?_⟩
  unfold Cr_image_d
  rw [cr_stage_high_l]
  exact ct_factor_image_l Z s.order g h.order h.generic image

/-- 保留来源阶段的条件资格，得到整个目标秩片段的有界代表。 -/
theorem cr_rank_rep_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) {p b : (N).Domain} {B : M.Domain}
    (image : Cr_image_d hZFC h B b) (sub : M.MemberSubset B W) (member : (N).mem p b) :
    ∃ s : Cr_stage_m Z ω η, ∃ r : Ft_rep_m I G,
      M.mem r.condition s.conditions ∧ M.mem r.graph W ∧ Fn0_d r.condition B r.graph ∧
      ft_class_l Z h.order h.generic r = (k) p := by
  obtain ⟨s,p₀,eq⟩ := cr_stage_cover_l hZFC h p
  let g := h.low_generic_l hZFC s
  obtain ⟨b₀,i₀⟩ := ft_image_total_l Z s.order g B
  have ib := ct_factor_image_l Z s.order g h.order h.generic i₀
  have same := (ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) ib image).mpr rfl
  have pm := (cr_to_high_member_l Z h.order h.generic ω η p b).mpr member
  rw [← same, ← eq, cr_stage_high_l] at pm
  have low := (ct_factor_member_l Z s.order g h.order h.generic h.omega s.rank s.carrier h.carrier p₀ b₀).mp pm
  obtain ⟨r,er,fn⟩ := ft_image_representative_l Z s.order g i₀ low
  let t := ct_factor_rep_l Z r
  have ht : M.mem t.condition W :=
    ((h.carrier t.condition).mp (h.generic.proper _ t.generic).1).1
  obtain ⟨μ,hμ,small⟩ := ZFC.inaccessible_member_small_l hZFC h.omega above regular strong h.rank ht
  obtain ⟨_,_,_,graph⟩ := ZF.v_small_function_l Z regular hμ small ht h.rank (fn.mono_target_l I sub)
  refine ⟨s,t,r.generic.1,graph,fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩
  exact (congrArg (ct_factor_l Z s.order g h.order h.generic) er).trans
    ((cr_stage_high_l hZFC h s p₀).symm.trans (congrArg (k) eq))

end YesMetaZFC.SetTheory.Stationary
