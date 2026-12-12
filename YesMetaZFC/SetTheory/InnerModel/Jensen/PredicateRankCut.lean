import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.RankTableLocal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 相对 Jensen 并类的秩切片

收集给定累积层内的全部相对构造对象，用一个共同 Jensen 层容纳它们。
在下一层取这个共同层的秩表，再按给定序数截断，得到并类中的实际秩切片。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

theorem Ja_member_d.transitive_l {F x y : M.Domain} (hx : Ja_member_d F x) (yx : M.mem y x) :
    Ja_member_d F y := by
  obtain_dep ⟨a, X, oa, lev, xx⟩ := hx
  exact ⟨a, X, oa, lev, ja_value_trans_l K lev x xx y yx⟩

theorem ja_member_ordinal_l (F : M.Domain) {a : M.Domain} (oa : M.IsOrdinal a) : Ja_member_d F a := by
  obtain_dep ⟨s, os, hs⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨X, lev⟩ := ja_value_exists_l K F s
  exact ⟨s, X, os, lev, ja_value_ordinals_l K os lev a hs.predecessor_mem⟩

theorem ja_member_finite_l {F : M.Domain} {n} (f : Fin n → M.Domain) (hf : ∀ i, Ja_member_d F (f i)) :
    ∃ a X, M.IsOrdinal a ∧ Ja_value_d F a X ∧ ∀ i, M.mem (f i) X := by
  induction n with
  | zero =>
    obtain_dep ⟨a, ha⟩ := KP.exists_empty k
    obtain_dep ⟨X, hx⟩ := ja_value_exists_l K F a
    exact ⟨a, X, Structure.IsOrdinal.of_no_members ha, hx, fun i => i.elim0⟩
  | succ n ih =>
    obtain_dep ⟨a, X, oa, hx, all⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    obtain_dep ⟨T, ht⟩ := KP.exists_insert k X (f 0)
    obtain_dep ⟨b, Y, ob, hy, sub⟩ := ja_member_bound_l Z (F := F) (A := T) (fun x h =>
      ((ht x).mp h).elim (fun xx => ⟨a, X, oa, hx, xx⟩) (fun eq => eq.symm ▸ hf 0))
    exact ⟨b, Y, ob, hy, Fin.cases (sub _ ((ht _).mpr (.inr rfl)))
      (fun i => sub _ ((ht _).mpr (.inl (all i))))⟩

theorem ja_member_separation_l {F X : M.Domain} (hx : Ja_member_d F X) {n} (φ : Delta0UnarySchema n)
    (ρ : Env M n) (params : ∀ i, Ja_member_d F (ρ.bound i)) :
    ∃ Y, Ja_member_d F Y ∧ ∀ x, M.mem x Y ↔ M.mem x X ∧ φ.toUnarySchema.denote ρ x := by
  obtain_dep ⟨a, B, oa, lev, all⟩ := ja_member_finite_l Z (ρ.push X).bound (Fin.cases hx params)
  obtain_dep ⟨Y, yb, read⟩ := ja_separation_l Z oa lev (all 0) φ ρ (fun i => all i.succ)
  exact ⟨Y, ⟨a, B, oa, lev, yb⟩, read⟩

/-- 已在一层中出现的集合，可在该层内按外部秩界截断。 -/
theorem ja_rank_cut_l {F a Y X r V : M.Domain} (oa : M.IsOrdinal a) (lev : Ja_value_d F a Y)
    (xy : M.mem X Y) (ry : M.mem r Y) (rank : V_d I r V) :
    ∃ D, M.mem D Y ∧ ∀ x, M.mem x D ↔ M.mem x V ∧ M.mem x X := by
  obtain_dep ⟨T, _, E, _, f, fy, xt, table⟩ := ja_rank_local_l Z oa lev xy
  let η : Env M 2 := ⟨Fin.cases r (fun _ => f), fun _ => f⟩
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  have sat x : ψ.toUnarySchema.denote η x ↔ ∃ i, M.mem i r ∧ Rd_entry_d x i f := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D, dy, cut⟩ := ja_separation_l Z oa lev xy ψ η (Fin.cases ry (fun _ => fy))
  refine ⟨D, dy, fun x => (cut x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨xx, hx⟩
    obtain_dep ⟨i, ir, xi⟩ := (sat x).mp hx
    exact ⟨(table.rank_mem_l Z xi rank).mpr ir, xx⟩
  · rintro ⟨xv, xx⟩
    obtain_dep ⟨i, _, xi⟩ := table.2.2.1.2.1 x (table.1 X xt x xx)
    exact ⟨xx, (sat x).mpr ⟨i, (table.rank_mem_l Z xi rank).mp xv, xi⟩⟩

theorem ja_member_rank_cut_l (F : M.Domain) {r V : M.Domain} (rank : V_d I r V) :
    ∃ D, Ja_member_d F D ∧ ∀ x, M.mem x D ↔ M.mem x V ∧ Ja_member_d F x := by
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : UnarySchema 1 := ⟨closedₛ ja_member_m (.bound 1) .newest⟩
  obtain_dep ⟨A, sep⟩ := ZF.separation_exists_d Z φ ρ V
  have read x : M.mem x A ↔ M.mem x V ∧ Ja_member_d F x :=
    (sep x).trans (and_congr_right fun _ => readₛ ja_member_sat_l k ..)
  obtain_dep ⟨B, hb⟩ := KP.exists_insert k A r
  obtain_dep ⟨a, X, oa, lev, sub⟩ := ja_member_bound_l Z (F := F) (A := B) (fun x hx =>
    ((hb x).mp hx).elim (fun h => ((read x).mp h).2)
      (fun eq => eq.symm ▸ ja_member_ordinal_l Z F (v_ordinal_l I rank)))
  obtain_dep ⟨s, os, next⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨Y, hy⟩ := ja_value_exists_l K F s
  have xy := ja_value_mem_l K next.predecessor_mem lev hy
  have ry := ja_value_trans_l K hy X xy r (sub r ((hb r).mpr (.inr rfl)))
  obtain_dep ⟨D, dy, cut⟩ := ja_rank_cut_l Z os hy xy ry rank
  exact ⟨D, ⟨s, Y, os, hy, dy⟩, fun x => (cut x).trans (and_congr_right fun xv =>
    ⟨fun xx => ⟨a, X, oa, lev, xx⟩, fun hx => sub x ((hb x).mpr (.inl ((read x).mpr ⟨xv, hx⟩)))⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
