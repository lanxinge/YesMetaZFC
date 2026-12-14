import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageLowRelay

/-! # 在 K 的后继点选择可统一读回的共同层

只对最大的层使用低部子集的总量，从中另取首次包含全部低部子集的层。
小段迭代性质是在 K 内对实际的第一层证明后逐段搬出的，并不把它
外推至最大层。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
local_alias "ι" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ Dj_club_top_d.first_relays_l {v t G b Y V : D.Domain}
    (inf : D.IsInfiniteCardinal J o v) (next : D.IsHartogsNumber J t v)
    (club : Oc_club_filter_d t G) (top : Dj_club_top_d l t G b Y V)
    (stage : Dj_local_stage_d k ω t.val Y.val V.val) :
    ∃ P c B U f : D.Domain, D.IsPowerSetOf P v ∧ Dj_low_level_d l v t G P c B U ∧
      D.MemberSubset c b ∧ D.MemberSubset B Y ∧ D.IsSetInjectionFromTo J f B t ∧
      Dj_local_stage_d k ω t.val B.val U.val ∧ M.IsSetInjectionFromTo I f.val B.val t.val ∧
      Dj_relays_d k t.val B.val f.val := by
  have cm := dj_core_zfc_l C hw
  have wo := dj_core_omega_l Z hw
  have self : D.CardinalLessOrEqual J v v := ZF.exists_inclusionInjection W J (fun _ h => h)
  have vt := (next.2 v inf.1.1).mpr self
  have wt := (next.2 o (wo.isOrdinal l)).mpr inf.2
  have reg := ZFC.hartogs_regular_l J cm wo inf next
  obtainₛ P,pow := ⟪𝒫(v)⟫ via W
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W reg.isCardinal
  have lowpow : Dj_lower_power_d l v P := by
    intro x
    refine (pow x).trans ⟨fun xv => ⟨xv,?_⟩,And.left⟩
    have hv := ZF.hmem_of_subset_l J W reg.isLimitOrdinal inf.1.1.transitive xv vt self
    have hit := stage.2.2.2 x.val ((dj_region_l Z hw hh x.val).mp ((hh x).mpr hv))
    obtain_dep ⟨R,rk⟩ := ZF.v_exists_l J W reg.isCardinal.1
    obtain_dep ⟨T,i,tc,h,sm⟩ := hv
    exact .inr ⟨t,Y,V,R,top.2.2.2.1,rk,hit,
      ZF.rk_transitive_bound_l J W tc.1 reg.isCardinal h sm rk x tc.2.1⟩
  have big : ¬ D.CardinalLessOrEqual J P v := by
    intro small
    have lt := ZF.cardinalLess_powerSet W J pow
    exact lt.2 (ZF.equinumerous_of_cardinalLessOrEqual W J lt.1 small)
  obtain_dep ⟨c,B,U,low⟩ := dj_low_level_l cm wo inf vt reg club lowpow big top.2.2.2.1
  have cb := top.2.2.2.2 c
    ⟨low.limit.1,B,U,low.iterable,low.cut,low.level,(low.iterable.stage_l W).index⟩
  have by' := ja_value_mono_l (ZF.models_kpi_l W) cb low.level top.2.1
  obtainₛ _,inc := ⟪B ↪ Y⟫ using J via by'
  obtain_dep ⟨_,num⟩ := (top.cardinal_l cm wo wt reg club).2.symm W J
  obtain_dep ⟨f,inj⟩ := ZF.exists_compositionInjection W J inc num.1
  have im := dj_core_inner_l Z ω
  have rr := low.relays_l cm wo inf next club big inj
  refine ⟨P,c,B,U,f,pow,low,cb,by',inj,
    ⟨B.property,U.property,(dj_core_iterable_iff_l Z hw (d := t) (x := B) (u := U)).mp
      low.iterable,?_⟩,KP.kp_injection_image_l l k ι im.inj im.full inj,
      rr.image_l l k ι im.inj im.full⟩
  intro x hx
  have xh := (dj_region_l Z hw hh x).mpr hx
  let a : D.Domain := ⟨x,H.property.transitive_l Z xh⟩
  exact (low.high_l cm).hereditary_l (M := D) (x := a) cm wo inf next (fun _ h => h) reg
    (low.bound_l cm wo inf next big) club ((hh a).mp xh) (dj_core_internal_l Z hw wo a)

end YesMetaZFC.SetTheory.InnerModel
