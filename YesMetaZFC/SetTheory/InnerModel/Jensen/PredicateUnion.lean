import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 集合谓词在相对 Jensen 并类上的实际迹

先将已在并类中的一族集合放进共同层。谓词在整个并类上的迹因而已是
某一层上的迹，并在后继层成为元素。用这个集合替换谓词保留每一层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ja_member_d / ja_member_m (F x) in M using k :=
  ⟪∃ a Y, KP.ord0_sat_l(a) ∧ Ja_value_d(F,a,Y) ∧ x ∈ Y⟫

theorem ja_member_bound_l (Z : M.Models ZF) {F A : M.Domain}
    (all : ∀ x, M.mem x A → Ja_member_d F x) :
    ∃ b B, M.IsOrdinal b ∧ Ja_value_d F b B ∧ M.MemberSubset A B := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : BinarySchema 1 := ⟨closedₛ .conj (KP.ord0_m .newest) (.existsE (.conj
    (ja_value_m (.bound 3) (.bound 1) .newest) (.mem (.bound 2) .newest)))⟩
  have sat x a : φ.denote ρ x a ↔ M.IsOrdinal a ∧ ∃ Y, Ja_value_d F a Y ∧ M.mem x Y := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_mem_iff, KP.ord0_sat_l k, ja_value_sat_l]
    rfl
  obtain_dep ⟨D, rows⟩ := ZF.collection_exists_d Z φ ρ A (by
    intro x hx
    obtain_dep ⟨a, Y, oa, lev, xy⟩ := all x hx
    exact ⟨a, (sat x a).mpr ⟨oa, Y, lev, xy⟩⟩)
  let ψ : UnarySchema 1 := ⟨closedₛ KP.ord0_m .newest⟩
  obtain_dep ⟨J, sep⟩ := ZF.separation_exists_d Z ψ ρ D
  have ord a : M.mem a J ↔ M.mem a D ∧ M.IsOrdinal a :=
    (sep a).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l k ..)
  obtain_dep ⟨b, un⟩ := KP.exists_union k J
  have ob := Structure.IsOrdinal.of_union k un fun a ha => ((ord a).mp ha).2
  obtain_dep ⟨B, lev⟩ := ja_value_exists_l K F b
  refine ⟨b, B, ob, lev, fun x hx => ?_⟩
  obtain_dep ⟨a, ad, ax⟩ := rows x hx
  obtain_dep ⟨oa, Y, hy, xy⟩ := (sat x a).mp ax
  exact ja_value_mono_l K (fun i hi => (un i).mpr ⟨a, (ord a).mpr ⟨ad, oa⟩, hi⟩) hy lev x xy

theorem ja_union_trace_l (Z : M.Models ZF) (F : M.Domain) :
    ∃ U, Ja_member_d F U ∧ (∀ x, M.mem x U ↔ M.mem x F ∧ Ja_member_d F x) ∧
      ∀ a Y, M.IsOrdinal a → (Ja_value_d F a Y ↔ Ja_value_d U a Y) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : UnarySchema 1 := ⟨closedₛ ja_member_m (.bound 1) .newest⟩
  obtain_dep ⟨U, sep⟩ := ZF.separation_exists_d Z φ ρ F
  have read x : M.mem x U ↔ M.mem x F ∧ Ja_member_d F x :=
    (sep x).trans (and_congr_right fun _ => readₛ ja_member_sat_l k ..)
  obtain_dep ⟨b, B, ob, lev, sub⟩ := ja_member_bound_l Z fun x hx => ((read x).mp hx).2
  have cut : Ra_cut_d F B U := ⟨fun x xu => ⟨sub x xu, ((read x).mp xu).1⟩,
    fun x xb xf => (read x).mpr ⟨xf, b, B, ob, lev, xb⟩⟩
  obtain_dep ⟨s, os, bs⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨S, hs⟩ := ja_value_exists_l K F s
  have us := (ja_value_closed_l K os hs).2 B (ja_value_mem_l K bs.predecessor_mem lev hs) U cut
  refine ⟨U, ⟨s, S, os, hs, us⟩, read, fun a Y oa => ?_⟩
  have move {T} (h : Ja_value_d F a T) : Ja_value_d U a T :=
    ja_value_congr_l K oa h fun x hx => ⟨fun xf => (read x).mpr ⟨xf, a, T, oa, h, hx⟩,
      fun xu => ((read x).mp xu).1⟩
  obtain_dep ⟨T, ht⟩ := ja_value_exists_l K F a
  exact ⟨move, fun hy => ja_value_unique_l K (move ht) hy ▸ ht⟩

end YesMetaZFC.SetTheory.InnerModel
