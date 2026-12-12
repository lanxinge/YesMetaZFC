import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverLower
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowerHeight

/-! # 在 K 内部收集最早完整迹的全部低子集

同一个低部幂集一边由背景中的极限前鼠模型读出，另一边由 K 后继基数上的
可迭代 club 层读出。后者在 K 中有大共尾度，且它以前的层只含 κ 小的低部。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theorem dj_core_iterable_l {κ : M.Domain} (it : Dj_iterable_d k κ Y V) :
    ∃ m H F : D.Domain, Dj_iterable_d l m H F := by
  have st := it.stage_l Z
  obtain_dep ⟨δ, T, A, _, _, kd, _, move, _⟩ := dj_compare_l Z st.ordinal it it
  obtain_dep ⟨d, B, U, mouse, _⟩ := (move.iterable_l Z it).ordinal_subset_mouse_l Z hw kd
    ((move.subsets_l Z (fun _ h => h)).mp st.index) (fun _ h => h)
  obtain_dep ⟨s, code⟩ := pc_triple_exists_l k d B U
  have cs : Dj_mouse_code_d k ω s := ⟨d, B, U, code, mouse⟩
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨w, wo⟩ := ZF.exists_omega W
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  let t : D.Domain := ⟨s, dj_core_of_single_l Z (.inr ⟨s, cs, dj_mouse_construct_self_l Z s⟩)⟩
  have cw : Dj_mouse_code_d k w.val s := eq.symm ▸ cs
  obtain_dep ⟨m, H, F, _, h⟩ := (im.dj_mouse_l W Z (s := t) wo (eq.symm ▸ hw)).mpr cw
  exact ⟨m, H, F, h.2.1⟩

theorem Dj_cutoff_d.club_l {d t : D.Domain} (wk : M.mem ω d.val)
    (card : D.IsCardinal J d) (next : D.IsHartogsNumber J t d)
    (cut : Dj_cutoff_d k ω d.val U V b Y) :
    ∃ P F a B A : D.Domain, Oc_club_filter_d t F ∧ Dj_low_level_d l d t F P a B A ∧
      ¬ D.CardinalLessOrEqual J P d ∧
      ∀ x, M.mem x P.val ↔ M.MemberSubset x d.val ∧ M.mem x Y := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨w, wo⟩ := ZF.exists_omega W
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun z => M.mem z d.val) eq) wk
  have inf : D.IsInfiniteCardinal J w d := ⟨card, ZF.exists_inclusionInjection W J (card.1.transitive w wd)⟩
  obtain_dep ⟨P, hp⟩ := dj_lower_power_l W d
  have absolute := dj_lower_power_core_l Z hw card.1 hp
  have read x : M.mem x P.val ↔ M.MemberSubset x d.val ∧ M.mem x Y :=
    (absolute x).trans (and_congr_right fun xk => (cut.lower_l C hw wk xk).symm)
  have big : ¬ D.CardinalLessOrEqual J P d := by
    intro sm
    obtain_dep ⟨x, xv, np⟩ := cut.escape P.val (dj_core_small_l Z hw (a := P) (d := d) sm)
    exact np ((read x).mpr ⟨(cut.iterable.stage_l Z).ultra.base.bounds x xv, (cut.trace.1 x xv).1⟩)
  have dt := (next.2 d card.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo inf next
  obtain_dep ⟨F, club⟩ := oc_club_filter_exists_l W t
  obtain_dep ⟨_, _, _, it⟩ := dj_core_iterable_l C hw cut.iterable
  obtain_dep ⟨a, B, A, low⟩ := dj_low_level_l (dj_core_zfc_l C hw) wo inf dt reg club hp big it
  exact ⟨P, F, a, B, A, club, low, big, read⟩

end YesMetaZFC.SetTheory.InnerModel
