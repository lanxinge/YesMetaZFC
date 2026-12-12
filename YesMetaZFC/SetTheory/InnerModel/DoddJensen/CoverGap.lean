import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMeasure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClass
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 由临界点测度得到第一处缺失

若相对构造类中的 κ 子集和 κ 上的二元关系全在小壳中，测度在整个
相对类上正规。没有可测基数内模型时，故有第一个添加壳外关系的后继步。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ B j U Q : M.Domain} {Φ : List Lr_formula}

variable (k : M.Models KP) in
set_predicate Dj_gap_d / dj_gap_m (κ Q B U a) in M using k, k.1 :=
  ⟪∃ X Y R, Ja_value_d(U,a,X) ∧ ja_step_sat_l(U,X,Y) ∧
    R ∈ Y ∧ (R ⊆ κ ∨ R ⊆ Q) ∧ R ∉ B⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theorem dj_first_gap_l {b : M.Domain} (ob : M.IsOrdinal b) (h : Dj_gap_d κ Q B U b) :
    ∃ a X Y R, M.IsOrdinal a ∧ Ja_value_d U a X ∧ Ja_step_d U X Y ∧
      (∀ x, M.mem x X → (M.MemberSubset x κ ∨ M.MemberSubset x Q) → M.mem x B) ∧
      M.mem R Y ∧ (M.MemberSubset R κ ∨ M.MemberSubset R Q) ∧ ¬ M.mem R B := by
  let ρ : Env M 4 := ⟨fun i => [κ, Q, B, U].get i, fun _ => U⟩
  let φ : UnarySchema 4 := ⟨closedₛ dj_gap_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  have read a : φ.denote ρ a ↔ Dj_gap_d κ Q B U a := readₛ dj_gap_sat_l k ..
  obtain_dep ⟨a, oa, ha, min⟩ := ZF.ordinal_min_l Z φ ρ ob ((read b).mpr h)
  obtain_dep ⟨X, Y, R, lx, step, ry, rel, miss⟩ := (read a).mp ha
  refine ⟨a, X, Y, R, oa, lx, step, ?_, ry, rel, miss⟩
  intro x xx kind
  obtain_dep ⟨c, ca, P, lp, T, next, xt⟩ := (ja_value_equation_l K lx x).mp xx
  exact Classical.byContradiction fun no => min c ca ((read c).mpr ⟨P, T, x, lp, next, xt, kind, no⟩)

variable (hw : M.IsOmega ω) (h : Dj_hull_map_d k ω μ δ κ B j Φ)
  (u : Ed_filter_d I j κ κ U) (sq : M.IsCartesianProduct I Q κ κ)
include hw h u sq

theorem Dj_hull_map_d.total_l
    (all : ∀ R, Ja_member_d U R → (M.MemberSubset R κ ∨ M.MemberSubset R Q) → M.mem R B) :
    ∃ V, Dj_total_d κ U V := by
  obtain_dep ⟨V, vu, pred, _⟩ := ja_union_trace_l Z U
  refine ⟨V, ja_member_ordinal_l Z U h.limit.1, vu, ?_⟩
  intro a Y oa ly ky vy
  have st := h.stage_l Z hw u ⟨a, oa, ly⟩ ky sq (fun x xy => all x ⟨a, Y, oa, ly, xy⟩)
  have cut : Ra_cut_d U Y V := ⟨fun x xv =>
    ⟨ja_value_trans_l K ly V vy x xv, ((pred x).mp xv).1⟩,
    fun x xy xu => (pred x).mpr ⟨xu, a, Y, oa, ly, xy⟩⟩
  exact st.restrict_l Z oa ly (fun _ h => h) ky cut

theorem Dj_hull_map_d.gap_l {D : M.Domain} (wk : M.mem ω κ) (no : ¬ Im_measurable_d Z)
    (sub : M.MemberSubset D B) :
    ∃ a X Y R, M.IsOrdinal a ∧ Ja_value_d U a X ∧ Ja_step_d U X Y ∧
      (∀ x, M.mem x X → (M.MemberSubset x κ ∨ M.MemberSubset x Q) → M.mem x D) ∧
      M.mem R Y ∧ (M.MemberSubset R κ ∨ M.MemberSubset R Q) ∧ ¬ M.mem R D ∧
      (M.mem κ X → Dj_stage_d κ X U) := by
  have missing : ∃ b, M.IsOrdinal b ∧ Dj_gap_d κ Q D U b := by
    apply Classical.byContradiction
    intro fail
    apply no
    obtain_dep ⟨_, total⟩ := h.total_l Z hw u sq (by
      rintro R ⟨a, Y, oa, ly, ry⟩ rel
      obtain_dep ⟨b, ba, X, lx, T, step, rt⟩ := (ja_value_equation_l K ly R).mp ry
      exact sub R (Classical.byContradiction fun miss =>
        fail ⟨b, oa.mem ba, X, T, R, lx, step, rt, rel, miss⟩))
    exact total.inner_l Z hw wk
  obtain_dep ⟨b, ob, m⟩ := missing
  obtain_dep ⟨a, X, Y, R, oa, lx, step, low, ry, rel, rb⟩ := dj_first_gap_l Z ob m
  exact ⟨a, X, Y, R, oa, lx, step, low, ry, rel, rb,
    fun kx => h.stage_l Z hw u ⟨a, oa, lx⟩ kx sq (fun x hx r => sub x (low x hx r))⟩

end YesMetaZFC.SetTheory.InnerModel
