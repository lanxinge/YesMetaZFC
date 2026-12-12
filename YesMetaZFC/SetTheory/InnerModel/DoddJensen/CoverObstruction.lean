import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalSmall
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRegular

/-! # 临界点处有完整 K 关系时的第一个反例层

在原像的 K 切片中取第一处缺失。其前驱层已含临界点，且不能是 K 中的
κ 小集合。有可数交时，前驱层的每个低关系都属于一个严格更早的层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U X V a : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

structure Dj_break_d (k : M.Models KP) (ω κ Q U a X V : M.Domain) : Prop where
  ordinal : M.IsOrdinal a
  level : Ja_value_d U a X
  cut : Ra_cut_d U X V
  stage : Dj_stage_d κ X V
  old : ∀ x, M.mem x X → (M.MemberSubset x κ ∨ M.MemberSubset x Q) → Dj_core_d k ω x
  large : ¬ Dj_small_d k ω κ X
  fresh : ∃ Y R s, Ja_step_d U X Y ∧ M.mem R Y ∧ (M.MemberSubset R κ ∨ M.MemberSubset R Q) ∧
    ¬ Dj_core_d k ω R ∧ M.SuccessorOf s κ ∧ Ra_generated_d k ω U Y s R

variable (hw : M.IsOmega ω)
include hw

theorem Dj_lift_d.break_l (inf : M.IsInfiniteCardinal I ω μ)
    (h : Dj_lift_d k ω μ δ κ τ η B j A Φ) (u : Ed_filter_d I j κ κ U)
    (sq : M.IsCartesianProduct I Q κ κ) (agree : Dj_agree_d k ω κ Q A) (no : ¬ Im_measurable_d Z) :
    ∃ a X V, Dj_break_d k ω κ Q U a X V := by
  have wk : M.mem ω κ := ((ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I inf.1 inf.2).elim
    (fun eq => eq.symm ▸ h.lower) (h.limit.1.transitive μ h.lower ω)
  have amen := h.amen_l Z hw u sq agree
  obtain_dep ⟨a, X, Y, R, s, oa, lx, step, low, ry, rel, miss, stage, _, _, ks, gen⟩ :=
    h.toDj_hull_map_d.small_gap_l C hw inf u sq no h.subLevel
      (fun x _ xl => agree x (dj_core_of_single_l Z (.inl xl)))
  have fresh : ¬ Dj_core_d k ω R := fun r => miss (agree R r rel)
  have large : ¬ Dj_small_d k ω κ X := fun size =>
    fresh (amen.step_l C hw h.limit.1 wk (ja_value_trans_l (ZF.models_kpi_l Z) lx) size step R ry).1
  have kx : M.mem κ X := by
    apply Classical.byContradiction
    intro nx
    have sub : M.MemberSubset a κ := by
      rcases KP.ordinal_trichotomy_l k oa h.limit.1 with eq | lt | gt
      · exact eq ▸ fun _ h => h
      · exact h.limit.1.transitive a lt
      · exact (nx (ja_value_ordinals_l (ZF.models_kpi_l Z) oa lx κ gt)).elim
    have plain := (h.toDj_hull_map_d.below_l Z hw u oa lx nx).1
    balance [large, dj_jensen_small_l, h.limit.1]
  obtain_dep ⟨V, cut⟩ := ra_cut_exists_l k U X
  exact ⟨a, X, V, oa, lx, cut, (stage kx).restrict_l Z oa lx (fun _ h => h) kx cut,
    fun x xx kind => h.level.transitive_l Z (low x xx kind), large, Y, R, s, step, ry, rel, fresh, ks, gen⟩

theorem Dj_break_d.earlier_l (wk : M.mem ω κ) (sq : M.IsCartesianProduct I Q κ κ)
    (br : Dj_break_d k ω κ Q U a X V) (cc : Dj_cc_d ω κ V) {p : M.Domain} (px : M.mem p X)
    (rel : M.MemberSubset p κ ∨ M.MemberSubset p Q) :
    ∃ b Y T, M.mem b a ∧ Ja_value_d U b Y ∧ Ra_cut_d U Y T ∧ M.mem κ Y ∧ M.mem p Y ∧
      Dj_small_d k ω κ Y ∧ Dj_core_d k ω T := by
  let K := ZF.models_kpi_l Z
  have it := br.stage.countable_iterable_l C hw cc
  have lev := ja_value_trace_l K br.ordinal br.level br.cut
  obtain_dep ⟨b, Y, T, ob, ba, ly, cut, ky, py, _, tc, gen⟩ :=
    it.critical_segment_l Z hw br.ordinal lev sq px rel
  have part := it.initial_l Z ⟨b, a, ob, br.ordinal, ba, ly, lev, cut⟩ ky
  have gen' : Ra_generated_d k ω T Y κ p := by
    obtain_dep ⟨P, β, L, E, cp, oβ, ord, seed, hull⟩ := gen
    have eq := ra_cut_unique_l Z.1 cp cut
    subst P
    exact ⟨T, β, L, E, ⟨fun i hi => ⟨(cut.1 i hi).1, hi⟩, fun _ _ hi => hi⟩, oβ, ord, seed, hull⟩
  have size := part.critical_small_l C hw wk gen'
  have before : M.mem b a := by
    rcases KP.ordinal_trichotomy_l k ob br.ordinal with eq | lt | gt
    · have same := ja_value_unique_l K (eq ▸ ly) lev
      exact (br.large (same ▸ size)).elim
    · exact lt
    · exact (KP.mem_irrefl_d k a (ba a gt)).elim
  have sub := ja_value_mono_l K ba ly lev
  have same i (iy : M.mem i Y) : M.mem i V ↔ M.mem i U :=
    ⟨fun iv => (br.cut.1 i iv).2, br.cut.2 i (sub i iy)⟩
  exact ⟨b, Y, T, before, ja_value_congr_l K ob ly same,
    ⟨fun i hi => ⟨(cut.1 i hi).1, (same i (cut.1 i hi).1).mp (cut.1 i hi).2⟩,
      fun i iy iu => cut.2 i iy ((same i iy).mpr iu)⟩, ky, py, size, tc⟩

end YesMetaZFC.SetTheory.InnerModel
