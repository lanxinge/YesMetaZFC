import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUniverse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseLocal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull
import YesMetaZFC.Model.SetTheory.LevyReflection.Hereditary

/-! # 用生成界截取鼠模型集

生成界小于 θ 的鼠模型代码都属于 H(θ)。任一完整秩切片均能从足够高的
这个集合恢复。保留后继生成界使得较早模型的局部恢复直接适用。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ s A : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_short_d / dj_short_m (ω θ s) in M using k, k.1 :=
  ⟪∃ D X U γ ρ p, Rd_triple_d(s,D,X,U) ∧ Dj_mouse1_d(ω,D,X,U) ∧
    ρ ∈ θ ∧ KP.succ0_sat_l(ρ,γ) ∧ Dj_gen1_d(ω,D,X,U,ρ,p)⟫

variable (k : M.Models KP) in
set_predicate Dj_basis_d / dj_basis_m (ω θ A) in M using k :=
  ⟪∀ s, s ∈ A ↔ Dj_short_d(ω,θ,s)⟫

theorem Dj_short_d.mouse_l {k : M.Models KP} (h : Dj_short_d k ω θ s) : Dj_mouse_code_d k ω s := by
  obtain_dep ⟨D, X, U, _, _, _, t, m, _⟩ := h
  exact ⟨D, X, U, t, m⟩

theorem Dj_gen1_d.enlarge_l (K : M.Models KPi) {D X U ρ p ν : M.Domain}
    (st : Dj_stage_d D X U) (g : Dj_gen1_d (KPi.models_iff_l.mp K).1 ω D X U ρ p)
    (le : M.MemberSubset ρ ν) (lt : M.mem ν D) : Dj_gen1_d (KPi.models_iff_l.mp K).1 ω D X U ν p := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨_, fin, ord, P, β, L, T, cut, ob, order, ins, hull⟩ := g
  obtain_dep ⟨S, add⟩ := KP.exists_insert k ν p
  obtain_dep ⟨a, oa, lev⟩ := st.level
  have tr := ja_value_trans_l K lev
  refine ⟨lt, fin, ord, P, β, L, S, cut, ob, order, add, ?_, hull.2.1, ?_⟩
  · intro x hx
    exact ((add x).mp hx).elim (tr ν (tr D st.index ν lt) x)
      (fun e => e.symm ▸ hull.1 p ((ins p).mpr (.inr rfl)))
  · intro E se close
    exact hull.2.2 E (fun x hx => se x ((add x).mpr (((ins x).mp hx).imp (le x) id))) close

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theorem Ra_generated_d.bound_l {X U ρ p μ : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω μ) (g : Ra_generated_d k ω U X ρ p)
    (size : M.CardinalLessOrEqual I ρ μ) : M.CardinalLessOrEqual I X μ := by
  obtain_dep ⟨_, _, _, _, _, ob, order, add, hull⟩ := g
  obtain_dep ⟨_, _, _, _, fn, _, _, _, _, _, _, closed⟩ := hull.chain_l Z hw ob order
  exact ZFC.fc_hull_bound_l I C hw inf fn inf.2 (ZF.infinite_insert_l I Z hw inf size add) closed

theorem Dj_short_d.small_l {H : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (wθ : M.mem ω θ) (hh : H_d I θ H) (h : Dj_short_d k ω θ s) : M.mem s H := by
  obtain_dep ⟨D, X, U, γ, ρ, p, ⟨q, xu, dq⟩, m, rt, _, g⟩ := h
  obtain_dep ⟨μ, mt, inf, small, _⟩ := ZF.common_cardinal_l I Z lim.1 wθ rt wθ
  have st := m.2.1.stage_l Z
  obtain_dep ⟨a, _, lx⟩ := st.level
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lx
  have xh := (hh X).mpr (ZF.hmem_of_subset_l I Z lim tr (fun _ hx => hx) mt (g.2.2.2.bound_l C hw inf small))
  have dh := ZF.h_transitive_l I Z hh X xh D st.index
  have uh := ZF.h_subsets_l I Z lim hh xh U m.2.2.1
  balance [ZF.h_kpair_limit_l Z]

theorem dj_basis_l {H : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (wθ : M.mem ω θ) (hh : H_d I θ H) : ∃ A, Dj_basis_d k ω θ A := by
  let φ : UnarySchema 2 := ⟨closedₛ dj_short_m (.bound 2) (.bound 1) .newest⟩
  let η : Env M 2 := ⟨Fin.cases θ (fun _ => ω), fun _ => ω⟩
  have read s : φ.denote η s ↔ Dj_short_d k ω θ s := readₛ dj_short_sat_l k ..
  obtain_dep ⟨A, ha⟩ := ZF.separation_exists_d Z φ η H
  exact ⟨A, fun s => (ha s).trans ⟨fun p => (read s).mp p.2,
    fun h => ⟨h.small_l C hw lim wθ hh, (read s).mpr h⟩⟩⟩

theorem Dj_core_d.support_l {x : M.Domain} (hw : M.IsOmega ω) (hx : Dj_core_d k ω x) :
    ∃ θ A, M.IsLimitOrdinal θ ∧ M.mem ω θ ∧ Dj_basis_d k ω θ A ∧ Dj_mouse_construct_d A x := by
  obtain_dep ⟨r, B, ⟨V, hv, read⟩, h⟩ := hx
  obtain_dep ⟨δ, W, rank, lim, wd, hh, rd, _⟩ := ZFC.lr_hereditary_l C hw [] r
  have rδ := ZF.v_ordinal_height_l Z rank (v_ordinal_l I hv) rd
  obtain_dep ⟨A, basis⟩ := dj_basis_l C hw lim wd hh
  have slice : Dj_slice_d k ω r B := ⟨V, hv, read⟩
  refine ⟨δ, A, lim, wd, basis, Dj_mouse_construct_d.mono_l Z (slice.collect_l Z hw ?_) h⟩
  intro t tb
  obtain_dep ⟨tv, D, X, U, code, m⟩ := (read t).mp tb
  obtain_dep ⟨γ, p, g⟩ := m.2.2.2
  have st := m.2.1.stage_l Z
  have dr := ZF.v_ordinal_height_l Z hv st.ordinal (rd_triple_mem_l code (v_transitive_l I hv) tv).1
  obtain_dep ⟨ρ, _, suc⟩ := KP.ordinal_successor_l k (st.ordinal.mem g.1)
  have lt := oc_succ_in_lim_l k st.limit_l g.1 suc
  have small := lim.1.transitive r rδ ρ ((v_ordinal_l I hv).transitive D dr ρ lt)
  exact (dj_mouse_construct_self_l Z A).transitive_l Z ((basis t).mpr
    ⟨D, X, U, γ, ρ, p, code, m, small, suc, g.enlarge_l (ZF.models_kpi_l Z) st (fun x h => (suc x).mpr (.inl h)) lt⟩)

end YesMetaZFC.SetTheory.InnerModel
