import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureEnumeration
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCutoff
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullBounded

/-! # 层内临界点枚举给出 K 中的遗传大小界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ X U F P f : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 枚举和自变量都在临界壳中，故整个传递值域在坍塌下逐点固定。 -/
theoremₛ Dj_iterable_d.small_member_l {x} (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (it : Dj_iterable_d k κ X U) (en : Ra_enumerable_d κ X) (xx : M.mem x X) :
    Dj_small_d k ω κ x := by
  obtain_dep ⟨T, g, _, tr, xt, gx, fn, onto⟩ := en x xx
  obtain_dep ⟨a, oa, lx⟩ := (it.stage_l Z).level
  obtain_dep ⟨A, H, Y, W, j, b, u, cut, core, _, ug, ly, _, sub, gen⟩ :=
    it.critical_core_l Z hw oa lx gx
  have small := sub.critical_small_l C hw wk gen
  have lev := ja_value_trace_l K oa lx cut
  have gh := core.range.1.1.output_mem_of_pairMember ug
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have inside : M.MemberSubset T H := by
    intro v vt
    obtain_dep ⟨i, iv⟩ := onto v vt
    let ρ : Env M 2 := ⟨Fin.cases i (fun _ => g), fun _ => i⟩
    have read y : φ.denote ρ y ↔ Rd_entry_d i y g := readₛ rd_entry0_sat_l Z.1 ..
    have ih := core.range.1.1.output_mem_of_pairMember (core.fixed i (fn.bound_l iv).1)
    have vx := (rd_entry_transitive_l (ja_value_trans_l K lx) gx iv).2
    obtain_dep ⟨y, yh, _, iy⟩ := core.witness_l Z hw oa lev φ ρ (Fin.cases ih (fun _ => gh))
      vx ((read v).mpr iv)
    exact (fn0_function_l k fn).1.2 i y v ((read y).mp iy) iv ▸ yh
  obtain_dep ⟨F, iso, _, _⟩ := core.collapse
  obtain_dep ⟨y, yy, xy⟩ := iso.function.2.1 x (inside x xt)
  have ty := ja_value_trans_l K ly
  have eq := mc_fixed_transitive_l K tr inside xt (iso.toMc_map_d.canonical_l K ty xy)
  have xY : M.mem x Y := eq.symm ▸ yy
  exact small.sub_l Z hw (it.stage_l Z).ordinal (small.1.transitive_l Z xY) (ty x xY)

end YesMetaZFC.SetTheory.InnerModel
