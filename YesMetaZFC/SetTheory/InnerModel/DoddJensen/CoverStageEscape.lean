import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageHigh
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerEnumeration
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverUniverse

/-! # 低部判断的两种背景

K 内 Hτ 全为 K 内低部，或 K 内 Vτ 的实际序数枚举不在背景的低部。
第二支尤其与所有对角极限均为外测度迹的截断不相容。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F X V T R : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw


def Dj_high_escape_d (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) (t : (dj_core_model_l Z ω).Domain) : Prop :=
  let D := dj_core_model_l Z ω
  let J := kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw))
  ∃ T γ f : D.Domain, V_d J t T ∧ D.IsCardinal J γ ∧ D.MemberSubset t γ ∧
    D.IsSetBijectionFromTo J f γ T ∧ ¬ Dj_lower_d (ZF.modelsKP Z) f.val

theoremₛ Dj_local_stage_d.high_or_escape_l {t}
    (s : Dj_local_stage_d k ω δ X V) (ct : D.IsCardinal J t) :
    (∀ y : D.Domain, Dj_hered_d k ω t.val y.val → Dj_lower_d l y) ∨ Dj_high_escape_d Z hw t := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨G,rk⟩ := ZF.v_exists_l J W ct.1
  obtain_dep ⟨γ,cγ,f,bij⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) G
  have tg : D.MemberSubset t γ := by
    rcases KP.ordinal_trichotomy_l l ct.1 cγ.1 with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact cγ.1.transitive t lt
    obtain_dep ⟨_,rev,_⟩ := ZF.exists_inverseBijectionWithPairs W J bij
    have sub : D.MemberSubset t G := fun _ h => ZF.v_ordinal_mem_l J W rk h
    obtain_dep ⟨_,inc⟩ := ZF.exists_inclusionInjection W J sub
    exact (ZF.cardinal_not_le_member_l J W ct gt
      (ZF.exists_compositionInjection W J inc rev.1)).elim
  by_cases low : Dj_lower_d k f.val
  · left
    have og := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp cγ.1
    have tr := image_transitive_l (M := D) (N := M) Subtype.val im.full (v_transitive_l J rk)
    have fn := KP.kp_bijection_image_l l k Subtype.val im.inj im.full bij
    obtain_dep ⟨d,Y,H,m,gd,sub⟩ := dj_lower_enum_mouse_l Z hw s.2.2.1 low og tr fn
    obtain_dep ⟨q,tag⟩ := pc_triple_exists_l k d Y H
    have cs : Dj_mouse_code_d k ω q := ⟨d,Y,H,tag,m⟩
    obtain ⟨cm,cy,ch⟩ := Dj_mouse_construct_d.coordinates_l Z tag
    let d' : D.Domain := ⟨d,dj_core_of_single_l Z (.inr ⟨q,cs,cm⟩)⟩
    let Y' : D.Domain := ⟨Y,dj_core_of_single_l Z (.inr ⟨q,cs,cy⟩)⟩
    let H' : D.Domain := ⟨H,dj_core_of_single_l Z (.inr ⟨q,cs,ch⟩)⟩
    have it := (dj_core_iterable_iff_l Z hw (d := d') (x := Y') (u := H')).mpr m.2.1
    obtain_dep ⟨R,rd⟩ := ZF.v_exists_l J W (it.stage_l W).ordinal
    obtain_dep ⟨R',rt⟩ := ZF.v_exists_l I Z ((KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ct.1)
    intro y hy
    have yg := (rk_image_mem_l W Z Subtype.val im.inj im.full rk rt y).mpr (hy.rank_l Z hw ct rt)
    exact .inr ⟨d',Y',H',R,it,rd,sub y.val yg,
      ZF.v_mono_l J W rk rd (fun a ha => (it.stage_l W).ordinal.transitive γ gd a (tg a ha)) y yg⟩
  · exact .inr ⟨G,γ,f,rk,cγ,tg,bij,low⟩

theoremₛ Dj_high_escape_d.no_outer_l {t d : D.Domain} {U V b Y}
    (esc : Dj_high_escape_d Z hw t)
    (wk : M.mem ω d.val) (card : D.IsCardinal J d)
    (cut : Dj_cutoff_d k ω d.val U V b Y) (out : Dj_outer_d k ω d.val Y V) : False := by
  obtain_dep ⟨_,_,f,_,_,_,_,no⟩ := esc
  exact no (out.core_lower_l C hw wk card cut f.property)

end YesMetaZFC.SetTheory.InnerModel
