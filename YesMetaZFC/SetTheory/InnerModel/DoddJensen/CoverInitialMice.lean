import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverGenerated
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverIntersection

/-! # 首个缺口的每个真初段只含低部的 κ 子集

先在真初段中取保持给定子集的规范壳，再在整个前驱层中给坍塌编号。
只在所得 K 小集上使用可数交，全层无须可迭代。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U a X V : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (h : Dj_lift_d k ω μ δ κ τ η B j A Φ) (u : Ed_filter_d I j κ κ U)
  (sq : M.IsCartesianProduct I Q κ κ) (agree : Dj_agree_d k ω κ Q A)
  (wide : Lr_wide_d ω κ) (br : Dj_break_d k ω κ Q U a X V)
include hw inf h u sq agree wide br

omit hw inf h u sq agree wide br in
theoremₛ Dj_iterable_d.subset_lower_l (Z : M.Models ZF) {κ X U x}
    (it : Dj_iterable_d (ZF.modelsKP Z) κ X U)
    (xx : M.mem x X) (sub : M.MemberSubset x κ) : Dj_lower_d (ZF.modelsKP Z) x := by
  have ok := (it.stage_l Z).ordinal
  obtain_dep ⟨d, Y, W, _, _, kd, lim, step, _, _⟩ := dj_compare_l Z ok it it
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨H, rank⟩ := ZF.v_exists_l I Z lim.1
  obtain_dep ⟨T, rt⟩ := ZF.v_exists_l I Z ok
  exact .inr ⟨d, Y, W, H, step.iterable_l Z it, rank, (step.subsets_l Z sub).mp xx,
    (ZF.v_unfold_l I Z rank x).mpr ⟨κ, T, kd, rt, fun i ix => ZF.v_ordinal_mem_l I Z rt (sub i ix)⟩⟩

namespace Dj_break_d

omit inf in
theoremₛ small_initial_l {b Y} (ba : M.mem b a) (ly : Ja_value_d U b Y)
    (ky : M.mem κ Y) (sm : Dj_small_d k ω κ Y) :
    ∃ W, Ra_cut_d U Y W ∧ Dj_cc_d ω κ W ∧ Dj_iterable_d k κ Y W := by
  have sub := ja_value_mono_l K (br.ordinal.transitive b ba) ly br.level
  have same x (xy : M.mem x Y) : M.mem x U ↔ M.mem x V :=
    ⟨br.cut.2 x (sub x xy), fun xv => (br.cut.1 x xv).2⟩
  obtain_dep ⟨W, tr⟩ := ra_cut_exists_l k V Y
  have raw : Ra_cut_d U Y W := by
    apply ra_cut_iff_l.mpr
    intro x
    exact (ra_cut_iff_l.mp tr x).trans (and_congr_right fun xy => (same x xy).symm)
  have st := br.stage.restrict_l Z (br.ordinal.mem ba) (ja_value_congr_l K (br.ordinal.mem ba) ly same) sub ky tr
  have cc : Dj_cc_d ω κ W := fun _ fn =>
    h.family_meet_l Z hw sq agree wide u sm (fun x xw => (raw.1 x xw).2) fn
      (fun _ x ix => (raw.1 x (fn.bound_l ix).2).1)
  exact ⟨W, raw, cc, st.countable_iterable_l C hw cc⟩

omit agree wide sq in
private theoremₛ shrink_l {b Y x} (ob : M.IsOrdinal b) (ly ky) (xy : M.mem x Y) (xk : M.MemberSubset x κ) :
    ∃ d T r, M.IsOrdinal d ∧ M.MemberSubset d b ∧ Ja_value_d U d T ∧ M.mem κ T ∧ M.mem x T ∧
      M.SuccessorOf r κ ∧ Ra_generated_d k ω U T r x := by
  obtainₛ _, inc := ⟪κ ↪ B⟫ using I via (h.trans κ (h.toLr_map_d.src_l h.move))
  obtain_dep ⟨_, size⟩ := h.size
  obtain_dep ⟨d, T, od, db, lt, kt, xt, _, r, kr, gen⟩ := ja_subset_hull_l C hw inf br.stage.ordinal
    (ZF.exists_compositionInjection Z I inc size) (fun y hy => .inl ((u y).mp hy).1) ob ly ky xy (.inl xk)
  exact ⟨d, T, r, od, db, lt, kt, xt, kr, gen⟩

theoremₛ proper_l .. (ba ly xy xk) : Dj_lower_d k x := by
  have ob := br.ordinal.mem ba
  by_cases ky : M.mem κ Y
  · obtain_dep ⟨d, T, r, od, db, lt, kt, xt, kr, gen⟩ := br.shrink_l C hw inf h u ob ly ky xy xk
    have da := ordinal_down_l k od br.ordinal db ba
    have sm := br.generated_l Z hw sq od lt (ja_value_mem_l K da lt br.level) kt
      (fun i ir => ((kr i).mp ir).imp_right (Z.1.eq_of_same_members i κ)) gen
    obtain_dep ⟨_, _, _, it⟩ := br.small_initial_l C hw h u sq agree wide da lt kt sm
    exact it.subset_lower_l Z xt xk
  · exact .inl ⟨b, Y, ⟨ob, (h.toDj_hull_map_d.normal_l Z hw u).below_l Z ob ly ky⟩, xy⟩

theoremₛ nonlower_l .. (xx xk)
    (miss : ¬ Dj_lower_d k x) :
    (∃ r, M.SuccessorOf r κ ∧ Ra_generated_d k ω U X r x) ∧
    ∃ b Y, M.SuccessorOf a b ∧ Ja_value_d U b Y ∧ Ja_step_d U Y X ∧ ¬ M.mem x Y := by
  have old {b Y} (ba : M.mem b a) (ly : Ja_value_d U b Y) : ¬ M.mem x Y :=
    fun xy => miss (br.proper_l C hw inf h u sq agree wide ba ly xy xk)
  constructor
  · obtain_dep ⟨d, T, r, od, da, lt, _, xt, kr, gen⟩ :=
      br.shrink_l C hw inf h u br.ordinal br.level br.stage.index xx xk
    have eq : d = a := by
      rcases KP.ordinal_trichotomy_l k od br.ordinal with eq | lt' | gt
      · exact eq
      · exact (old lt' lt xt).elim
      · exact (KP.mem_irrefl_d k a (da a gt)).elim
    subst d
    exact ⟨r, kr, ja_value_unique_l K lt br.level ▸ gen⟩
  · obtain_dep ⟨b, ba, Y, ly, T, step, xt⟩ := (ja_value_equation_l K br.level x).mp xx
    obtain_dep ⟨d, od, bd⟩ := KP.ordinal_successor_l k (br.ordinal.mem ba)
    obtain_dep ⟨S, ls⟩ := ja_value_exists_l K U d
    obtain rfl := ja_step_unique_l K step (ja_successor_l K (br.ordinal.mem ba) bd ly ls)
    have eq := (dj_successor_le_l k (br.ordinal.mem ba) br.ordinal bd ba).resolve_right (fun da => old da ls xt)
    subst d
    exact ⟨b, Y, bd, ly, ja_value_unique_l K ls br.level ▸ step, old ba ly⟩

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
