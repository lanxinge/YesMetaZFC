import YesMetaZFC.SetTheory.InnerModel.Jensen.RankTableExtend

/-! # 相对 Jensen 层中的局部秩表

旧宏层内的秩证书在共同定义域上一致。将它们合成旧载体的秩表，再沿每个
实际微后继延长。宏层归纳只需要旧层是新层的成员。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Rk_local_d / rk_local_m (C x) in M using k, k.1 :=
  ⟪∃ T ∈ C, ∃ D ∈ C, ∃ f ∈ C, x ∈ T ∧ Rk_table_d(T,D,f)⟫

variable (k : M.Models KP) in
private set_predicate Rk_pool_d / rk_pool_m (T p) in M using k, k.1 :=
  ⟪∃ U ∈ T, ∃ D ∈ T, ∃ f ∈ T, Rk_table_d(U,D,f) ∧ p ∈ f⟫

private theorem rk_merge_local_l (Z : M.Models ZF) {P a C T : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d P a C) (hT : M.mem T C) (tr : M.TransitiveSet T)
    (loc : ∀ x, M.mem x T → Rk_local_d T x) : ∃ E g, M.mem E C ∧ M.mem g C ∧ Rk_table_d T E g := by
  let k := ZF.modelsKP Z
  let ρ : Env M 1 := ⟨fun _ => T, fun _ => T⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ rk_pool_m (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (rk_table_delta_l ..) (.mem ..)))) }
  let ψ : Delta0UnarySchema 0 := {
    code := closedₛ KP.ord0_m .newest
    delta0 := deltaₛ KP.ord0_delta_l _ }
  let η : Env M 0 := ⟨Fin.elim0, fun _ => T⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Rk_pool_d T p := by
    simp only [φ, schema_eval, rk_pool_sat_l k]; rfl
  obtain_dep ⟨E, eC, cut⟩ := ja_separation_l Z oa lev hT ψ η (fun i => i.elim0)
  have ep r : M.mem r E ↔ M.mem r T ∧ M.IsOrdinal r := by
    simp only [cut r, ψ, schema_eval, KP.ord0_sat_l k]; rfl
  obtain_dep ⟨δ, od, part⟩ := KP.ordinal_part_l k tr
  have oe : M.IsOrdinal E := (Z.1.eq_of_same_members δ E (fun x => (part x).trans (ep x).symm)) ▸ od
  obtain_dep ⟨g, gC, pool⟩ := ja_separation_l Z oa lev hT φ ρ (fun _ => hT)
  have entry x r : Rd_entry_d x r g ↔ ∃ U, M.mem U T ∧ ∃ D, M.mem D T ∧ ∃ f, M.mem f T ∧
      Rk_table_d U D f ∧ Rd_entry_d x r f := by
    constructor
    · rintro ⟨p, pair, pg⟩
      obtain_dep ⟨U, hU, D, hD, f, hf, tab, pf⟩ := (sat p).mp ((pool p).mp pg).2
      exact ⟨U, hU, D, hD, f, hf, tab, p, pair, pf⟩
    · rintro ⟨U, hU, D, hD, f, hf, tab, p, pair, pf⟩
      exact ⟨p, pair, (pool p).mpr ⟨tr f hf p pf, (sat p).mpr ⟨U, hU, D, hD, f, hf, tab, pf⟩⟩⟩
  have bounds {x r : M.Domain} (xr : Rd_entry_d x r g) : M.mem x T ∧ M.mem r E := by
    obtain_dep ⟨U, hU, D, hD, f, hf, tab, xr⟩ := (entry x r).mp xr
    have ⟨xu, rd⟩ := tab.2.2.1.bound_l xr
    exact ⟨tr U hU x xu, (ep r).mpr ⟨tr D hD r rd, tab.2.1.mem rd⟩⟩
  have same {x r s : M.Domain} (xr : Rd_entry_d x r g) (xs : Rd_entry_d x s g) : r = s := by
    obtain_dep ⟨_, _, _, _, _, _, tab, xr⟩ := (entry x r).mp xr
    obtain_dep ⟨_, _, _, _, _, _, tab', xs⟩ := (entry x s).mp xs
    balance [tab.agrees_l]
  have fn : Fn0_d T E g := by
    refine ⟨fun p pg => ?_, fun x hx => ?_, fun _ _ _ _ _ _ => same⟩
    · obtain_dep ⟨U, _, D, _, f, _, tab, pf⟩ := (sat p).mp ((pool p).mp pg).2
      obtain_dep ⟨x, _, r, _, pair⟩ := tab.2.2.1.1 p pf
      have ⟨hx, hr⟩ := bounds ⟨p, pair, pg⟩
      exact ⟨x, hx, r, hr, pair⟩
    · obtain_dep ⟨U, hU, D, hD, f, hf, xu, tab⟩ := loc x hx
      obtain_dep ⟨r, _, xr⟩ := tab.2.2.1.2.1 x xu
      have xr' := (entry x r).mpr ⟨U, hU, D, hD, f, hf, tab, xr⟩
      exact ⟨r, (bounds xr').2, xr'⟩
  refine ⟨E, g, eC, gC, tr, oe, fn, fun x _ r _ xr => ?_⟩
  obtain_dep ⟨U, hU, D, hD, f, hf, tab, xr⟩ := (entry x r).mp xr
  have ⟨xu, rd⟩ := tab.2.2.1.bound_l xr
  have lab := tab.2.2.2 x xu r rd xr
  have lift {y s : M.Domain} (ys : Rd_entry_d y s f) := (entry y s).mpr ⟨U, hU, D, hD, f, hf, tab, ys⟩
  refine ⟨fun y hy s _ ys => ?_, fun b br => ?_⟩
  · obtain_dep ⟨t, td, yt⟩ := tab.2.2.1.2.1 y (tab.1 x xu y hy)
    exact (same ys (lift yt)).symm ▸ lab.1 y hy t td yt
  · obtain_dep ⟨y, hy, s, _, ys, bs⟩ := lab.2 b br
    exact ⟨y, hy, s, (bounds (lift ys)).2, lift ys, bs⟩

variable (k : M.Models KP) in
private set_predicate Rk_available_d / rk_available_m (C T) in M using k, k.1 :=
  ⟪∃ E ∈ C, ∃ g ∈ C, Rk_table_d(T,E,g)⟫

private theorem rk_macro_local_l (Z : M.Models ZF) {P a C T W : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d P a C) (hT : M.mem T C) (tr : M.TransitiveSet T)
    (stage : Ja_step_d P T W) (inc : M.MemberSubset W C) (loc : ∀ x, M.mem x T → Rk_local_d T x) :
    ∀ x, M.mem x W → Rk_local_d C x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨ω, hw, nat⟩ := KPi.exists_omega_l K
  obtain_dep ⟨_, F, fn, zero, next, inside, _, cover⟩ := ja_step_finite_l Z hw tr stage
  obtain_dep ⟨E, g, eC, gC, tab⟩ := rk_merge_local_l Z oa lev hT tr loc
  have base : Rk_available_d C T := ⟨E, eC, g, gC, tab⟩
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => C), fun _ => T⟩
  let φ : UnarySchema 2 := ⟨closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
    (rk_available_m (.bound 3) .newest))⟩
  have sat i : φ.denote ρ i ↔ ∀ U, Rd_entry_d i U F → Rk_available_d C U := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1,
      rk_available_sat_l k]; rfl
  have complete i := (sat i).mp (ZF.mem_ind_l M Z I φ ρ (by
    intro i ih
    apply (sat i).mpr
    intro V iv
    rcases ((nat i).mp (fn.input_mem_of_pairMember iv)).2.1 with empty | ⟨j, ji, suc⟩
    · exact fn.1.2 i T V (zero i empty) iv ▸ base
    · obtain_dep ⟨U, _, ju⟩ := fn.2.2 j ((hw.isOrdinal k).transitive i (fn.input_mem_of_pairMember iv) j ji)
      obtain_dep ⟨D, dC, f, fC, table⟩ := (sat j).mp (ih j ji) U ju
      have step := next j i U V suc ju iv
      have hU := inside j U ju
      have hV := inside i V iv
      obtain_dep ⟨E, g, eC, gC, tab⟩ := table.extend_depth_l Z oa lev (inc U hU.1) dC fC (inc V hV.1)
        (ra_micro_spec_l k step).1 hV.2 (ra_micro_depth_l k hU.2 step)
      exact ⟨E, eC, g, gC, tab⟩) i)
  intro x hx
  obtain_dep ⟨i, U, iu, xu⟩ := (cover x).mp hx
  obtain_dep ⟨D, hd, f, hf, tab⟩ := complete i U iu
  exact ⟨U, inc U (inside i U iu).1, D, hd, f, hf, xu, tab⟩

/-- 任意带谓词 Jensen 层都有内部秩证书，背景只用 ZF。 -/
theorem ja_rank_local_l (Z : M.Models ZF) {P a C x : M.Domain} (oa : M.IsOrdinal a)
    (lev : Ja_value_d P a C) (hx : M.mem x C) : Rk_local_d C x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let ρ : Env M 1 := ⟨fun _ => P, fun _ => P⟩
  let φ : UnarySchema 1 := ⟨closedₛ .imp (KP.ord0_m .newest)
    (.forallE (.imp (ja_value_m (.bound 2) (.bound 1) .newest)
      (Formula.forallMem .newest (rk_local_m (.bound 1) .newest))))⟩
  have sat b : φ.denote ρ b ↔ (M.IsOrdinal b → ∀ V, Ja_value_d P b V → ∀ x, M.mem x V → Rk_local_d V x) := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_forall_iff, Formula.satisfies_forallMem_iff,
      KP.ord0_sat_l k, ja_value_sat_l, rk_local_sat_l k]; rfl
  apply (sat a).mp (ZF.mem_ind_l M Z I φ ρ ?_ a) oa C lev x hx
  intro a ih
  apply (sat a).mpr
  intro oa C lev x hx
  obtain_dep ⟨b, hb, T, t, W, step, hx⟩ := (ja_value_equation_l K lev x).mp hx
  have loc := (sat b).mp (ih b hb) (oa.mem hb) T t
  have inc y hy := (ja_value_equation_l K lev y).mpr ⟨b, hb, T, t, W, step, hy⟩
  balance [rk_macro_local_l, ja_value_mem_l, ja_value_trans_l]

end YesMetaZFC.SetTheory.InnerModel
