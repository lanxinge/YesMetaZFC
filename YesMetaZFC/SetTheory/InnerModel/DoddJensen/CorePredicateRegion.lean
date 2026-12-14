import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIterates
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSpan

/-! # 同一有界谓词计算所有中间基数处的 K 遗传片段
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ T i a R A x f P Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

/-- 一个关系谓词，连同从其上端开始的统一构造界。 -/
def Dj_local_pred_d (p : M.Models KP) (ω i δ R : M.Domain) : Prop :=
  M.IsSetRelationOn (kp_pair_l p) R i ∧ Dj_core_d p ω R ∧
    ∀ x, Dj_hered_d p ω δ x → Ja_member_d R x

variable {t : D.Domain} (wt : M.mem ω t.val) (ct : D.IsCardinal J t)
  (it : M.mem i t.val) (lev : Ja_value_d R t.val Y)
include wt ct it lev

/-- 这个等式也适用于谓词不再生成整个 K 的较高基数。 -/
theoremₛ Dj_core_d.predicate_part_l (cr : Dj_core_d k ω R) (rel : M.IsSetRelationOn I R i) (x : M.Domain) :
    M.mem x Y ↔ Dj_hered_d k ω t.val x ∧ Ja_member_d R x := by
  have im := dj_core_inner_l Z ω
  have ot := (KP.kp_ord_image_l l k e im.inj im.full).mp ct.1
  let r : D.Domain := ⟨R,cr⟩
  let u : D.Domain := ⟨i,t.property.transitive_l Z it⟩
  obtainₛ Q,sq := ⟪i ×ₖ i⟫
  have h := dj_bounded_hered_l C hw wt ct (v := u) it sq cr (.inr (by
    intro p pr
    obtain_dep ⟨a,b,tag⟩ := rel.1 p pr
    obtain ⟨ai,bi⟩ := rel.2 a b ⟨p,tag,pr⟩
    exact (sq p).mpr ⟨a,ai,b,bi,tag⟩))
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W ct
  have hr := (hh r).mp ((dj_region_l Z hw hh R).mpr h)
  obtain_dep ⟨B,lb⟩ := ja_value_exists_l (ZF.models_kpi_l W) r t
  have out : Ja_value_d R t.val B.val := Ja_value_d.image_l (M := D) (N := M)
    e im.inj im.full (A := r) (a := t) (Y := B) lb
  obtain rfl := ja_value_unique_l (ZF.models_kpi_l Z) lev out
  rw [← dj_region_l Z hw hh x]
  constructor
  · intro xb
    let y : D.Domain := ⟨x,B.property.transitive_l Z xb⟩
    have hy := (ja_predicate_bound_l (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) wt ct hr lb (x := y)).mp xb
    exact ⟨(hh y).mpr hy.1,t.val,B.val,ot,out,xb⟩
  rintro ⟨xh,α,X,oa,lx,xx⟩
  let y : D.Domain := ⟨x,H.property.transitive_l Z xh⟩
  apply (ja_predicate_bound_l (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) wt ct hr lb (x := y)).mpr
  let b : D.Domain := ⟨α,dj_core_ordinal_l Z α oa⟩
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l (ZF.models_kpi_l W) r b
  have raw : Ja_value_d R α L.val := Ja_value_d.image_l (M := D) (N := M)
    e im.inj im.full (A := r) (a := b) (Y := L) ll
  have eq := ja_value_unique_l (ZF.models_kpi_l Z) raw lx
  exact ⟨(hh y).mp xh,b,L,(KP.kp_ord_image_l l k e im.inj im.full (a := b)).mpr oa,ll,
    Eq.mpr (congrArg (M.mem x) eq) xx⟩

theoremₛ Dj_core_d.predicate_height_l (cr rel) : Ra_height_d t.val Y := by
  have im := dj_core_inner_l Z ω
  have ot := (KP.kp_ord_image_l l k e im.inj im.full).mp ct.1
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z ot
  intro x
  refine ⟨fun xt => ⟨ja_value_ordinals_l (ZF.models_kpi_l Z) ot lev x xt,ot.mem xt⟩,?_⟩
  rintro ⟨xy,ox⟩
  have h := ((cr.predicate_part_l C hw wt ct it lev rel x).mp xy).1
  exact KP.v_ordinal_height_l k rank ox (h.rank_l Z hw ct rank)

theoremₛ Dj_local_pred_d.level_l (sub : M.MemberSubset t.val δ)
    (pred : Dj_local_pred_d k ω i δ R) : Dj_region_d k ω t.val Y := by
  intro x
  rw [pred.2.1.predicate_part_l C hw wt ct it lev pred.1 x]
  refine ⟨And.left,fun hx => ⟨hx,?_⟩⟩
  obtain_dep ⟨T,a,at',rest⟩ := hx
  exact pred.2.2 x ⟨T,a,sub a at',rest⟩

end YesMetaZFC.SetTheory.InnerModel
