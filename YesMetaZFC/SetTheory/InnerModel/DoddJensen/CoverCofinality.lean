import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCutoff
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCountable

/-! # 最早完整测度迹的共尾度下界

给极限层以前的每一层取一个幂集编号上界。若某列层号所对应的上界仍有共同界，
从测度迹选出编号超过该界的集合，它的出现层就严格超过列中所有层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ U V b Y σ P f : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Dj_bound_row_d / dj_bound_row_m (U f c j) in M using e :=
  ⟪∃ T, Ja_value_d(U,c,T) ∧ ∀ x ∈ T, ∀ i, rd_entry0_sat_l(x,i,f) → i ∈ j⟫

variable (cut : Dj_cutoff_d k ω κ U V b Y) (en : Dj_enum_d k ω κ σ P f)
include cut en

theorem Dj_cutoff_d.cofinal_l :
    ∃ g, Fn0_d b σ g ∧ ∀ v, M.mem v σ → ∃ d, M.mem d b ∧
      ∀ c j, Rd_entry_d c j g → M.mem j v → M.mem c d := by
  let φ : BinarySchema 2 := ⟨closedₛ dj_bound_row_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => U), fun _ => U⟩
  have sat c j : φ.denote ρ c j ↔ Dj_bound_row_d U f c j := readₛ dj_bound_row_sat_l Z.1 ..
  obtain_dep ⟨g, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := b) (Y := σ) (by
    intro c cb
    obtain_dep ⟨T, lt⟩ := ja_value_exists_l K U c
    obtain_dep ⟨j, js, high⟩ := en.bound T (cut.before c cb T lt)
    exact ⟨j, js, (sat c j).mpr ⟨T, lt, high⟩⟩)
  refine ⟨g, fn0_of_function_l k fn, ?_⟩
  intro v vs
  obtain_dep ⟨T, tm, inc⟩ := en.below v vs
  obtain_dep ⟨x, xv, nt⟩ := cut.escape T tm
  obtain_dep ⟨d, db, L, ll, xl⟩ := (ja_limit_l K cut.limit cut.layer x).mp (cut.trace.1 x xv).1
  have xp := (en.power x).mpr ⟨(cut.iterable.stage_l Z).ultra.base.bounds x xv,
    (cut.before d db L ll).1.transitive_l Z xl⟩
  obtain_dep ⟨i, _, xi⟩ := en.graph.2.1 x xp
  refine ⟨d, db, ?_⟩
  intro c j cj jv
  obtain_dep ⟨S, ls, high⟩ := (sat c j).mp (pick c j cj)
  have cb := fn.input_mem_of_pairMember cj
  have no : ¬ M.mem x S := by
    intro xs
    have ij := high x xs i xi
    exact nt (inc x i xi ((en.ordinal.mem vs).transitive j jv i ij))
  rcases cut.limit.1.compare_eq_l Z.1 cb db with eq | lt | gt
  · subst c
    exact (no (ja_value_unique_l K ll ls ▸ xl)).elim
  · exact lt
  · exact (no (ja_value_mono_l K ((cut.limit.1.mem cb).transitive d gt) ll ls x xl)).elim

theorem Dj_cutoff_d.wide_l (wide : Lr_wide_d ω σ) : Lr_wide_d ω b := by
  obtain_dep ⟨g, gf, high⟩ := cut.cofinal_l C en
  intro F fn
  obtain_dep ⟨h, hf, comp⟩ := ZF.exists_compositionFunction Z I (fn0_function_l k fn) (fn0_function_l k gf)
  obtain_dep ⟨v, vs, bound⟩ := wide h (fn0_of_function_l k hf)
  obtain_dep ⟨d, db, low⟩ := high v vs
  refine ⟨d, db, ?_⟩
  intro i c ic
  obtain_dep ⟨j, _, cj⟩ := gf.2.1 c (fn.bound_l ic).2
  exact low c j cj (bound i j ((comp i j).mpr ⟨(fn.bound_l ic).1, c, ic, cj⟩))

end YesMetaZFC.SetTheory.InnerModel
