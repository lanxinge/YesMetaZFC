import YesMetaZFC.SetTheory.Stationary.FullExtensionQuotient
import YesMetaZFC.SetTheory.Stationary.FullHeightBound
import YesMetaZFC.SetTheory.Stationary.FullRankModel
import YesMetaZFC.SetTheory.Collapse.RelationMap

/-! # 扩张内部集合商与原始塔秩片段的精确对应

每个低秩塔元素都由地面低秩函数表示；反向则读取内部商图的真实定义域。
因此两边以关系形成满双射，无需选择代表函数。原始塔的外延性随完整前驱
对应下降到扩张内部关系，实际 Mostowski 坍缩遂成为同构。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZF : M.Models ZF)
variable {V P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l hZF order generic

noncomputable def Fe_corresponds_d (e : M.Domain → E.Domain) (V : M.Domain) (q : E.Domain)
    (p : Ft_raw_m hZF order generic) (B : E.Domain) : Prop :=
  ∃ r : Ft_rep_m (kp_pair_l (ZF.modelsKP hZF)) G,
    Fe_bounded_d hZF V r ∧ ft_class_l hZF order generic r = p ∧ Rd_entry_d (e r.graph) B q

variable {e : M.Domain → E.Domain} {A q C L : E.Domain}
  (quot : Fe_quotient_d hZF (G := G) e V A q C L)
include quot

theorem Fe_corresponds_d.target_l {p B} (h : Fe_corresponds_d hZF order generic e V q p B) : E.mem B C := by
  obtain_dep ⟨r,_,_,hr⟩ := h
  exact (quot.function.bound_l hr).2

theorem Fe_corresponds_d.equality_l {p r B D}
    (h : Fe_corresponds_d hZF order generic e V q p B)
    (k : Fe_corresponds_d hZF order generic e V q r D) : p = r ↔ B = D := by
  obtain_dep ⟨s,hs,rfl,sB⟩ := h
  obtain_dep ⟨t,ht,rfl,tD⟩ := k
  exact (ft_class_eq_l hZF order generic s t).trans (quot.equality s t B D hs ht sB tD).symm

theorem Fe_corresponds_d.member_l {p r B D}
    (h : Fe_corresponds_d hZF order generic e V q p B)
    (k : Fe_corresponds_d hZF order generic e V q r D) :
    (N).mem p r ↔ Rd_entry_d B D L := by
  obtain_dep ⟨s,hs,rfl,sB⟩ := h
  obtain_dep ⟨t,ht,rfl,tD⟩ := k
  exact (ft_class_member_l hZF order generic s t).trans (quot.membership s t B D hs ht sB tD).symm

omit quot in
theorem Fe_corresponds_d.source_l
    {ω : M.Domain} (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
    {jV p B} (image : Ft_image_d hZF order generic V jV)
    (h : Fe_corresponds_d hZF order generic e V q p B) : (N).mem p jV := by
  obtain_dep ⟨r,hr,rfl,_⟩ := h
  obtain_dep ⟨jW,hw,mem⟩ := ft_representative_member_l hZF order generic r
    (fn0_function_l (ZF.modelsKP hZF) hr.2)
  exact (ft_image_eq_l hZF order generic (fun _ hq => ft_generic_point_l hZF carrier generic hq) hw image).mpr rfl ▸ mem

theorem fe_corresponds_backward_l {ω : M.Domain}
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
    {jV} (image : Ft_image_d hZF order generic V jV) {B} (hB : E.mem B C) :
    ∃ p, (N).mem p jV ∧ Fe_corresponds_d hZF order generic e V q p B := by
  obtain_dep ⟨x,xB⟩ := (quot.range B).mp hB
  obtain ⟨r,hr,rfl⟩ := (quot.representatives x).mp (quot.function.bound_l xB).1
  have h : Fe_corresponds_d hZF order generic e V q (ft_class_l hZF order generic r) B := ⟨r,hr,rfl,xB⟩
  exact ⟨_,h.source_l hZF order generic carrier image,h⟩

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (above : M.mem ω m)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
variable {e : M.Domain → E.Domain} {A q C L : E.Domain}
  (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L)
include hω above regular strong rank carrier quot

theorem fe_corresponds_forward_l {jV p} (image : Ft_image_d Z order generic V jV)
    (hp : (N).mem p jV) : ∃ B, E.mem B C ∧ Fe_corresponds_d Z order generic e V q p B := by
  obtain_dep ⟨r,eq,_,hr,fn⟩ := ft_rank_representative_l hZFC hω above regular strong rank carrier order generic image hp
  have bounded : Fe_bounded_d Z V r := ⟨hr,fn0_of_function_l (ZF.modelsKP Z) fn⟩
  obtain_dep ⟨B,hB,rB⟩ := quot.function.2.1 (e r.graph) ((quot.representatives _).mpr ⟨r,bounded,rfl⟩)
  exact_pack ⟨B,hB,r,bounded,eq,rB⟩

/-- 外延性的关键是全体前驱仍在目标秩片段内，而非只检查某组选定代表。 -/
theorem fe_quotient_extensional_l {jV} (image : Ft_image_d Z order generic V jV)
    (trans : (N).TransitiveSet jV) : Wc_ext_d C L := by
  intro B hB D hD same
  obtain_dep ⟨p,hp,pB⟩ := fe_corresponds_backward_l Z order generic quot carrier image hB
  obtain_dep ⟨r,hr,rD⟩ := fe_corresponds_backward_l Z order generic quot carrier image hD
  apply (pB.equality_l Z order generic quot rD).mp
  apply (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic).1.eq_of_same_members
  intro s
  constructor
  · intro sp
    obtain_dep ⟨F,hF,sF⟩ := fe_corresponds_forward_l hZFC hω above regular strong rank carrier order generic quot image (trans p hp s sp)
    exact (sF.member_l Z order generic quot rD).mpr ((same F hF).mp ((sF.member_l Z order generic quot pB).mp sp))
  · intro sr
    obtain_dep ⟨F,hF,sF⟩ := fe_corresponds_forward_l hZFC hω above regular strong rank carrier order generic quot image (trans r hr s sr)
    exact (sF.member_l Z order generic quot pB).mpr ((same F hF).mpr ((sF.member_l Z order generic quot rD).mp sr))

end YesMetaZFC.SetTheory.Stationary
