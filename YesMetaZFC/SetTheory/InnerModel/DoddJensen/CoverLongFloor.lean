import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderFloor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescentFloor

/-! # 原像完整时，长扩张的最早下降界严格高于 K 后继

在 K 中，H(η) 对从 κ 到 H(η) 的 K 函数封闭。因而只要序数界不超过 η，
每个代表都能用原来的逆坍塌图直接求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A Q U S P E F X N p L D V G H f : M.Domain}
  {Φ Ψ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : K.Domain → M.Domain)
local_alias "v" => (⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩ : K.Domain)
local_alias "a" => (⟨η,dj_core_ordinal_l Z η g.height⟩ : K.Domain)

theoremₛ Dj_long_desc_d.least_l {α r} (oa : M.IsOrdinal α)
    (desc : Dj_long_desc_d k ω κ r δ α) :
    ∃ b, M.IsOrdinal b ∧ Dj_long_desc_d k ω κ r δ b ∧
      ∀ i, M.mem i b → ¬ Dj_long_desc_d k ω κ r δ i := by
  let φ : UnarySchema 4 := ⟨closedₛ dj_long_desc_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [ω,κ,r,δ].get i,fun _ => ω⟩
  have read i : φ.denote ρ i ↔ Dj_long_desc_d k ω κ r δ i := readₛ dj_long_desc_sat_l k ..
  obtain_dep ⟨b,ob,h,min⟩ := ZF.ordinal_min_l Z φ ρ oa ((read α).mpr desc)
  exact ⟨b,ob,(read b).mp h,fun i ib d => min i ib ((read i).mpr d)⟩

namespace Dj_reduction_d
variable (agree : Dj_agree_d k ω κ Q A)
include hw hd bad g agree

theoremₛ full_regular_l (wk : M.mem ω κ) : K.IsRegularCardinal J a := by
  have im := dj_core_inner_l Z ω
  obtainₛ o,ho := ⟪ωₛ[K]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have ov : K.mem o v := Eq.mpr (congrArg (fun w => M.mem w κ) eq) wk
  have card := (g.toDj_lift_d.regular_l Z hw g.square agree).isCardinal
  have iv : K.IsInfiniteCardinal J o v := ⟨card,ZF.exists_inclusionInjection W J (card.1.transitive o ov)⟩
  exact ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) ho iv (g.full_l C hw hd.1 bad.ordinal agree).1

theoremₛ long_floor_l {r α} (wk) (m : Dj_frame_d k κ E δ F r)
    (oa : M.IsOrdinal α) (d : Dj_long_desc_d k ω κ r δ α) : M.mem η α := by
  have reg := g.full_regular_l C hw hd bad agree wk
  have hh := (g.full_l C hw hd.1 bad.ordinal agree).2.2.1
  obtain_dep ⟨T,Y,chain⟩ := d
  obtain_dep ⟨n,u,nu,miss⟩ := m.escape_l Z hw g.targetTrans chain
  obtain ⟨cu,fn⟩ := chain.2.2.1 n u nu
  have im := dj_core_inner_l Z ω
  obtainₛ o,ho := ⟪ωₛ[K]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have we := g.height.transitive κ g.above ω wk
  have oe : K.mem o a := Eq.mpr (congrArg (fun w => M.mem w η) eq) we
  have small : M.MemberSubset η E := fun y ye => ZF.h_ordinal_l J W reg.isLimitOrdinal hh
    (α := ⟨y,dj_core_ordinal_l Z y (g.height.mem ye)⟩) ye
  apply Classical.byContradiction
  intro ne
  have sub : M.MemberSubset α E := by
    rcases KP.ordinal_trichotomy_l k oa g.height with same | lt | gt
    · exact same.symm ▸ small
    · exact g.sourceTrans α (small α lt)
    · exact (ne gt).elim
  exact miss (ZFC.h_function_l (dj_core_zfc_l C hw) ho reg oe hh (D := v) g.critical
    (dj_function_read_l Z hw (a := v) (h := ⟨u,cu⟩) (fn.mono_target_l sub)))

include inf wm in
theoremₛ long_l (no : ¬ Im_measurable_d Z) :
    ∃ r α, M.IsRestrictionOf I r j E ∧ Dj_region_map_d k ω κ E δ F r ∧
      M.IsOrdinal α ∧ M.mem η α ∧ Dj_long_desc_d k ω κ r δ α ∧
      ∀ b, M.mem b α → ¬ Dj_long_desc_d k ω κ r δ b := by
  have wk := g.limit.1.transitive μ g.lower ω wm
  have reg := g.full_regular_l C hw hd bad agree wk
  have hh := (g.full_l C hw hd.1 bad.ordinal agree).2.2.1
  obtain_dep ⟨r,res,m⟩ := g.elementary.region_l C hw reg.isLimitOrdinal
    (g.height.transitive κ g.above ω wk) hh g.targetTrans g.critical g.limit g.move
  obtainₛ _, sub := ⟪E ↪ B⟫ using I via (fun x xe => g.subLevel x (g.subPart x xe))
  obtain_dep ⟨_,sz⟩ := g.size
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨b,ob,d⟩ := m.descent_l C hw (hd.1.transitive μ md ω wm) (ZFC.hartogs_regular_l I C hw inf hd)
    md (ZF.exists_compositionInjection Z I sub sz) no
  obtain_dep ⟨α,oa,desc,first⟩ := d.least_l C ob
  exact ⟨r,α,res,m,oa,g.long_floor_l C hw hd bad agree wk m.toDj_frame_d oa desc,desc,first⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
