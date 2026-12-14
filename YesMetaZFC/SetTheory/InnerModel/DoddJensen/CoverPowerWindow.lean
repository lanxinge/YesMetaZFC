import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescentBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescentFloor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCoreRank

/-! # 核心模型超幂的良基性与最小下降界

只要可数交在 K 的全部低子集上成立，任意集合的 K 函数超幂都良基。
失败时，一个序数界同时反映这种失败和后继基数的可数共尾性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A Q U S P E F X V : M.Domain}
  {Φ Ψ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (ot : M.IsOrdinal τ)
  (g : Dj_reduction_d Z hw od ot μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "d" => (⟨δ, dj_core_ordinal_l Z δ od⟩ : K.Domain)
local_alias "t" => (⟨τ, dj_core_ordinal_l Z τ ot⟩ : K.Domain)
local_alias "v" => (⟨κ, dj_core_ordinal_l Z κ g.limit.1⟩ : K.Domain)
local_alias "a" => (⟨η, dj_core_ordinal_l Z η g.height⟩ : K.Domain)

open FilterZF

def Dj_power_wf_d (p : M.Models KP) (ω κ V : M.Domain) : Prop :=
  ∀ ⦃X u R c G q Y S⦄, Dj_core_d p ω X → Smem_d (kp_pair_l p) u X R →
    Dj_core_power_d p ω κ X V R c G q Y S → Wf_rel_d Y S

include hw in
theoremₛ dj_power_wf_l (cc : Dj_cc_d ω κ V) : Dj_power_wf_d k ω κ V := by
  intro X u R c G q Y S _ src ul
  have wf : Wf_rel_d X R := by
    intro T _ ne
    obtain_dep ⟨x, xt, min⟩ := KP.mem_minimal_exists_d k ne
    exact ⟨x, xt, fun y yt yx => min y yt ((src.2 y x).mp yx).2.2⟩
  exact rp_wf_of_countable_inter_l C hw wf ul.2 cc

namespace Dj_reduction_d
variable (agree : Dj_agree_d k ω κ Q A)
include hw od ot g agree

theoremₛ thin_of_bad_power_l {R} (wk : M.mem ω κ) (pow : Dj_power_d k ω κ R)
    (cut : Ra_cut_d U R V) (fail : ¬ Dj_power_wf_d k ω κ V) :
    ¬ Lr_wide_d ω η ∧ ¬ Lr_wide_d ω τ ∧ ¬ Dj_count_bound_d k ω μ ∧ Dj_separation_d k ω μ δ := by
  rcases g.cases with ⟨b, bk, _, _, _, _, _, _, _, x, cx, xb, out⟩ | ⟨_, _, _, _, other⟩
  · exact (out (agree x cx (.inl (fun i ix => g.limit.1.transitive b.val bk i (xb i ix))))).elim
  rcases other with ⟨⟨x, cx, loc, out⟩, _⟩ | ⟨_, _, u, t, uk, reg, _, _, cases'⟩
  · exact (out (agree x cx loc)).elim
  rcases cases' with thin | ⟨_, _, _, H, Y, _, cc, _, _, top, _⟩
  · exact ⟨thin.1, thin.2.1, thin.2.2.1, thin.2.2.2.1⟩
  have same : u = v := Subtype.ext uk
  subst u
  have vh : M.MemberSubset V H := by
    intro x xv
    obtain ⟨xr, xu⟩ := cut.1 x xv
    obtain ⟨xk, cx⟩ := (pow x).mp xr
    exact top.trace.2 x ((top.power_l C hw wk reg.isCardinal xk).mpr cx) xu
  exact (fail (dj_power_wf_l C hw (fun _ fn => cc _ (fn.mono_target_l vh)))).elim

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
