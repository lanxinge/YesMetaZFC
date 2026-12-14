import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowersComplete

/-! # 低部幂集的二择一

只要某个序数子集在 K 中却不在低部，所有更大无限 K 基数上的低部幂集
在 K 中都至多与该基数等大。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l


open Ideal
include hw

theoremₛ dj_lower_power_alternative_l {d} (wd : M.mem ω d.val) (card : D.IsCardinal J d) :
    (∀ x, M.MemberSubset x d.val → Dj_core_d k ω x → Dj_lower_d k x) ∨
      ∃ P, Dj_lower_power_d k d.val P ∧ Dj_small_d k ω d.val P := by
  obtain_dep ⟨P, pow⟩ := dj_lower_power_l W d
  have outer := dj_lower_power_core_l Z hw card.1 pow
  by_cases big : D.CardinalLessOrEqual J P d
  · exact .inr ⟨P.val, outer, dj_core_small_l Z hw big⟩
  left
  intro x xd cx
  let y : D.Domain := ⟨x, cx⟩
  obtain_dep ⟨_, S, slice, construct⟩ := cx
  by_cases ne : ∃ s, M.mem s S
  · obtain_dep ⟨s, ss⟩ := ne
    obtain_dep ⟨_, _, entries⟩ := slice
    obtain_dep ⟨_, _, _, _, mouse⟩ := ((entries s).mp ss).2
    obtain_dep ⟨_, _, _, it⟩ := dj_core_iterable_l C hw mouse.2.1
    obtainₛ o, wo := ⟪ωₛ[D]⟫ via W
    have im := dj_core_inner_l Z ω
    have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
    have od : D.mem o d := Eq.mpr (congrArg (fun i => M.mem i d.val) eq) wd
    have inf : D.IsInfiniteCardinal J o d := ⟨card, ZF.exists_inclusionInjection W J (card.1.transitive o od)⟩
    obtain_dep ⟨t, nt⟩ := ZF.exists_hartogsNumber W J d
    have dt := (nt.2 d card.1).mpr (ZF.exists_inclusionInjection W J fun _ p => p)
    have cm := dj_core_zfc_l C hw
    obtain_dep ⟨F, club⟩ := oc_club_filter_exists_l W t
    obtain_dep ⟨_, _, _, level⟩ := dj_low_level_l cm wo inf dt (ZFC.hartogs_regular_l J cm wo inf nt)
      club pow big it
    have sub : D.MemberSubset y d := fun i hi => xd i.val hi
    have yp := level.core_l cm wo inf nt big club sub (dj_core_internal_l Z hw wo y)
    exact ((outer x).mp yp).2
  · have hl : L_d S := l_ordinal_l K (Structure.IsOrdinal.of_no_members fun s ss => ne ⟨s, ss⟩)
    exact .inl (Dj_mouse_construct_d.of_l_seed_l Z hl construct)

end YesMetaZFC.SetTheory.InnerModel
