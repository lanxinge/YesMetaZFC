import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMapTrace

/-! # 遗传片段中每个成员上的两张限制图都在 K 内
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A Q U S P E F N p L D V G H f : M.Domain}
  {Φ Ψ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (ot : M.IsOrdinal τ)
  (g : Dj_reduction_d Z hw od ot μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "d" => (⟨δ, dj_core_ordinal_l Z δ od⟩ : K.Domain)
local_alias "t" => (⟨τ, dj_core_ordinal_l Z τ ot⟩ : K.Domain)

namespace Dj_reduction_d
variable (wd : M.mem ω δ) (next : K.IsHartogsNumber J t d)
include hw od ot g wd next

theoremₛ index_l {T} (te : M.mem T E) :
    ∃ e, M.mem e E ∧ M.IsSetInjectionFromTo I e T κ := by
  obtain_dep ⟨_, _, _, _, lim, dt, _⟩ := g.slice
  have m := g.toLr_map_d
  obtain_dep ⟨Y, ty⟩ := m.value_l (g.subLevel T (g.subPart T te))
  have yf := (m.mem_l Z hw ty g.part).mp te
  obtain_dep ⟨R, hr⟩ := ZF.h_exists_l J W (next.isCardinal W J)
  have eq : F = R.val := Z.1.eq_of_same_members _ _ fun x =>
    (g.targetPart x).trans (dj_region_l Z hw hr x).symm
  have yr : M.mem Y R.val := eq ▸ yf
  obtain_dep ⟨e, er, inj⟩ := dj_region_number_l Z hw (d := d) (t := t) wd dt lim next hr yr
  exact dj_pull_number_l Z hw m g.part g.move ty ⟨e, eq.symm ▸ er, inj⟩

theoremₛ trace_l .. (te) :
    ∃ r, Dj_core_d k ω r ∧ M.IsRestrictionOf I r j T :=
  g.elementary.trace_l Z hw g.sourceTrans g.targetTrans g.smallPart g.largePart g.critical
    g.move g.fixed te (g.index_l Z hw od ot wd next te)

theoremₛ transition_trace_l (h : Dj_reduction_d Z hw od ot μ ν ξ N p L D V G P H F Ψ)
    (q : Dj_transition_d k ω κ ν η ξ B j N p S G E H U f) .. (te) :
    ∃ r, Dj_core_d k ω r ∧ M.IsRestrictionOf I r f T :=
  q.elementary.trace_l Z hw g.sourceTrans h.sourceTrans g.smallPart h.smallPart g.critical
    q.move q.fixed te (g.index_l Z hw od ot wd next te)

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
