import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLowClosure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffHereditary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFunctionAgreement

/-! # 完整测度迹所在极限层对前驱层短函数封闭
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


variable {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (cut : Dj_cutoff_d k ω d.val U V b Y)
include hw wk card cut

theoremₛ Dj_cutoff_d.enumerable_l : Ra_enumerable_d d.val Y := by
  intro x xy
  obtain_dep ⟨T, tr, small, xt⟩ := cut.member_l C xy
  obtain_dep ⟨A, g, ty, ay, ad, gy, bij⟩ := cut.enumeration_l C hw wk card tr small
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .imp (.mem .newest (.bound 2)) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .imp (.mem ..) (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => g), fun _ => g⟩
  have read v i : φ.denote ρ v i ↔ (M.mem i A → Rd_entry_d i v g) := by
    simp only [schema_read, φ, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨f, fy, fn, choose⟩ := ja_uniform_l Z cut.limit.1 cut.layer
    (cut.iterable.stage_l Z).index ty φ ρ (Fin.cases ay (fun _ => gy)) (by
      intro i _
      by_cases ia : M.mem i A
      · obtain_dep ⟨v, vt, iv⟩ := bij.1.1.2.2 i ia
        exact ⟨v, vt, (read v i).mpr (fun _ => iv)⟩
      · exact ⟨x, xt, (read x i).mpr fun q => (ia q).elim⟩)
  refine ⟨T, f, ty, tr, xt, fy, fn, fun y yt => ?_⟩
  obtain_dep ⟨i, ia, iy⟩ := bij.2 y yt
  obtain_dep ⟨v, _, iv⟩ := fn.2.1 i (ad i ia)
  exact ⟨i, bij.1.1.1.2 i v y ((read v i).mp (choose i v iv) ia) iy ▸ iv⟩

theoremₛ Dj_break_d.closed_l {a X Q} (br : Dj_break_d k ω d.val Q U a X V)
    (yx : M.mem Y X) : Dj_low_closed_d d.val Y X := by
  have agree : Ra_agree_d d.val Y X := ⟨(cut.iterable.stage_l Z).index, ja_value_trans_l K br.level Y yx,
    cut.enumerable_l C hw wk card, fun R rx rd =>
      (cut.power_l C hw wk card rd).mpr (br.old R rx (.inl rd))⟩
  have coll : ∀ D, M.mem D Y → Ra_collect_d Y D := by
    intro D _ E ey _ n φ ρ
    exact cut.collect_l C hw wk ey φ ρ
  intro f fx hf
  exact hf.elim (agree.power f fx) (agree.function_l Z cut.limit.1 cut.layer br.ordinal br.level yx coll fx)

end YesMetaZFC.SetTheory.InnerModel
