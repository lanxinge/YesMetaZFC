import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverLocalGap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverLastPower

/-! # 原像和目标在同一底集上同时截断

若 κ 上有一个不属于低部的 K 子集，δ 处的共同可迭代层便不可能存在。
此时两个遗传片段的底集完全一致，且均由逆坍塌逐点固定该底集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S P Q U Y T i : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

include hw

variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (hd : M.IsHartogsNumber I δ μ)
include h hd

theoremₛ Dj_lift_d.seed_transfer_l {t E F : D.Domain}
    (wk : M.mem ω κ) (ct : D.IsCardinal J t) (te : t.val = η)
    (he : H_d J t E) (ef : Rd_entry_d E.val F.val j)
    (read : (⟨3, Relative.ja_value_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (fixed : Dj_fixed_seed_d k ω δ κ j i T) :
    Relative.Ja_value_d T η E.val ∧ Relative.Ja_value_d T τ F.val := by
  subst η
  have wt := h.height.transitive κ h.above ω wk
  have it := h.height.transitive κ h.above i fixed.1
  obtain_dep ⟨L, reg, lv⟩ := fixed.2.1.level_l C hw wt ct it (hd.1.transitive _ (h.below_l Z hd))
  have eq : L = E.val := Z.1.eq_of_same_members _ _ fun x => (reg x).trans (dj_region_l Z hw he x).symm
  subst L
  obtain_dep ⟨N, en, ly⟩ := lr_relative_l Z hw h.toLr_map_d read fixed.2.2.1 h.image lv
  have nf : N = F.val := h.toLr_map_d.unique_l en ef
  exact ⟨lv, Eq.mp (congrArg (fun z => Relative.Ja_value_d T τ z) nf) ly⟩

theoremₛ Dj_lift_d.lower_or_seed_l (wk) (sq : M.IsCartesianProduct I Q κ κ)
    (cases' : (∃ i T, Dj_fixed_seed_d k ω δ κ j i T) ∨ ∃ Y U, Dj_local_stage_d k ω δ Y U) :
    (∀ x, M.MemberSubset x κ → Dj_core_d k ω x → Dj_lower_d k x) ∨
      ∃ i T, Dj_fixed_seed_d k ω δ κ j i T := by
  rcases cases' with low | ⟨Y, U, stage⟩
  · exact .inr low
  let t : D.Domain := ⟨δ, dj_core_ordinal_l Z δ hd.1⟩
  let v : D.Domain := ⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩
  have im := dj_core_inner_l Z ω
  have card := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := t) (hd.isCardinal Z I)
  have wd := hd.1.transitive κ h.upper ω wk
  exact .inl fun x sub cx => stage.lower_l Z hw card
    (dj_bounded_hered_l C hw wd card (v := v) h.upper sq cx (.inl sub))

end YesMetaZFC.SetTheory.InnerModel
