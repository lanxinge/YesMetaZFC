import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerWindow

/-! # 关系完整时的实际超幂与下降反例
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A Q U S P E F X N p L D V G H f : M.Domain}
  {Φ Ψ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "M₀" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "v" => (⟨κ, dj_core_ordinal_l Z κ g.limit.1⟩ : M₀.Domain)

open FilterZF
namespace Dj_reduction_d
variable (agree : Dj_agree_d k ω κ Q A)
include hw inf wm hd bad g agree

theoremₛ power_l (no : ¬ Im_measurable_d Z) :
    ∃ R T, Dj_power_d k ω κ R ∧ Rel_ultra_d κ R T ∧ Ra_cut_d U R T ∧
      (∀ Y, Dj_core_d k ω Y → (∃ y, M.mem y Y) → ∀ r,
        ∃ c G p L S, Dj_core_power_d k ω κ Y T r c G p L S) ∧
      (Dj_power_wf_d k ω κ T ∨
       (¬ Lr_wide_d ω η ∧ ¬ Lr_wide_d ω τ ∧ ¬ Dj_count_bound_d k ω μ ∧ Dj_separation_d k ω μ δ) ∧
       ∃ b : M₀.Domain, M.mem η b.val ∧ M.mem b.val δ ∧ M₀.IsCofinality J v b ∧
         (∀ i, M.mem i b.val → ¬ Dj_descent_d k ω κ U i) ∧
         ∃ ν ξ N p L D V G H f W, Dj_reduction_d Z hw hd.1 bad.ordinal μ ν ξ N p L D V G P H F Φ ∧
           Dj_transition_d k ω κ ν η ξ B j N p S G E H U f ∧ M.mem b.val ν ∧ Rd_entry_d U U p ∧
           M.mem W N ∧ Dj_down_d κ U b.val W ∧ ∀ z, M.mem z W → Dj_core_d k ω z) := by
  obtain_dep ⟨R, T, pow, filt, cut⟩ := g.toDj_lift_d.core_filter_l Z hw g.filter agree
  refine ⟨R, T, pow, filt, cut, fun Y cy ne r => dj_core_power_exists_l Z hw v.property cy ne filt.base r, ?_⟩
  by_cases wf : Dj_power_wf_d k ω κ T
  · exact .inl wf
  have wk := g.limit.1.transitive μ g.lower ω wm
  have thin := g.thin_of_bad_power_l C hw hd.1 bad.ordinal agree wk pow cut wf
  have fall : ∃ b, M.IsOrdinal b ∧ Dj_descent_d k ω κ U b := by
    apply Classical.byContradiction
    intro none
    apply wf
    intro Y u r c G q L S cy m ul
    exact Classical.byContradiction fun fail => none (ul.descent_l Z hw g.limit.1 cy m
      (fun x xt => (cut.1 x xt).2) fail)
  obtain_dep ⟨a, oa, desc⟩ := fall
  obtain_dep ⟨b, ob, down, first⟩ := desc.least_l Z oa
  let r : M₀.Domain := ⟨b, dj_core_ordinal_l Z b ob⟩
  obtain ⟨eb, cf⟩ := g.descent_floor_l C hw hd.1 bad.ordinal agree (r := r) wk ob down first
  obtain ⟨bd, lift⟩ := g.descent_bound_l C hw inf wm hd bad no ob down first
  exact .inr ⟨thin, r, eb, bd, cf, first, lift⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
