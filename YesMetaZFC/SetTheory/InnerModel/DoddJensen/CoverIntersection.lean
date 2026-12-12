import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenability

/-! # 派生测度在 K 中 κ 小族上的可数交

把可数多个指标先界在某个 γ<κ 内。在像关系中，第 κ 列同时见证
这些行的交非空。由于图固定 γ 以下的每个指标，这个共同点可以反射回来。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U : M.Domain}
  {Φ : List Lr_formula}

variable (e : Extensional M) in
private set_predicate Dj_meet_d / dj_meet_m (γ D R a) in M using e :=
  ⟪∃ x ∈ a, ∀ i ∈ γ, i ∈ D → rd_entry0_sat_l(i,x,R)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (sq : M.IsCartesianProduct I Q κ κ) (agree : Dj_agree_d k ω κ Q A)
include h hw agree

private theorem Dj_lift_d.common_l {γ R S : M.Domain} (gk : M.mem γ κ)
    (rs : Rd_entry_d R S j) (sk : Dj_core_d k ω S) :
    ∃ x, M.mem x κ ∧ ∀ i, M.mem i γ → Rd_entry_d i κ S → Rd_entry_d i x R := by
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => S), fun _ => κ⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have hk := dj_core_ordinal_l Z (ω := ω) κ h.limit.1
  obtain_dep ⟨D, dk, sep⟩ := hk.sep_l Z hw φ ρ (Fin.cases hk (fun _ => sk))
  have read i : M.mem i D ↔ M.mem i κ ∧ Rd_entry_d i κ S :=
    (sep i).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  have da := agree D dk (.inl (fun i hi => ((read i).mp hi).1))
  have m := h.toLr_map_d
  obtain_dep ⟨E, de⟩ := m.value_l (h.subLevel D da)
  let ψ := dj_meet_m (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)
  let ξ (T W a : M.Domain) : Env M 4 := ⟨Fin.cases γ (Fin.cases T (Fin.cases W (fun _ => a))), fun _ => a⟩
  have sat T W a : Formula.satisfies (ξ T W a) ψ ↔ Dj_meet_d γ T W a := dj_meet_sat_l Z.1 ..
  have law := m.delta_l Z hw ψ (by simp -implicitDefEqProofs [ψ])
    (.existsMem _ (.forallMem _ (.imp (.mem ..) (rd_entry0_delta_l ..)))) (ξ D R κ) (ξ E S δ)
    (Fin.cases (h.fixed γ gk) (Fin.cases de (Fin.cases rs (fun _ => h.move))))
  have top : Dj_meet_d γ E S δ := ⟨κ, h.upper, fun i ig ie =>
    ((read i).mp ((m.mem_l Z hw (h.fixed i (h.limit.1.transitive γ gk i ig)) de).mpr ie)).2⟩
  obtain_dep ⟨x, xk, hit⟩ := (sat D R κ).mp (law.mpr ((sat E S δ).mpr top))
  exact ⟨x, xk, fun i ig ii => hit i ig ((read i).mpr ⟨h.limit.1.transitive γ gk i ig, ii⟩)⟩

include sq in
theorem Dj_lift_d.family_meet_l {T V F : M.Domain} (wide : Lr_wide_d ω κ)
    (u : Ed_filter_d I j κ κ U) (tk : Dj_small_d k ω κ T) (vu : M.MemberSubset V U)
    (fn : Fn0_d ω V F) (cover : ∀ i x, Rd_entry_d i x F → M.mem x T) :
    ∃ y, M.mem y κ ∧ ∀ i x, Rd_entry_d i x F → M.mem y x := by
  obtain_dep ⟨ht, f, hf, fi⟩ := tk
  obtain_dep ⟨R, rk, rq, row⟩ := dj_matrix_l Z hw h.limit.1 sq ht hf fi
  have ra := agree R rk (.inr rq)
  have m := h.toLr_map_d
  obtain_dep ⟨S, rs⟩ := m.value_l (h.subLevel R ra)
  have ft : Fn0_d ω T F := fn.retarget_l cover
  obtain_dep ⟨g, gf, comp⟩ := ZF.exists_compositionFunction Z I (fn0_function_l k ft) fi.1
  obtain_dep ⟨γ, gk, bound⟩ := wide g (fn0_of_function_l k gf)
  obtain_dep ⟨y, yk, hit⟩ := h.common_l Z hw agree gk rs (h.target R S ra rs)
  refine ⟨y, yk, ?_⟩
  intro i x ix
  have xu := vu x (fn.bound_l ix).2
  have xk := ((u x).mp xu).1
  have xt := cover i x ix
  obtain_dep ⟨a, ak, xa⟩ := fi.1.2.2 x xt
  have ag := bound i a ((comp i a).mpr ⟨(fn.bound_l ix).1, x, ix, xa⟩)
  have xb := h.subLevel x (agree x (ht.transitive_l Z xt) (.inl xk))
  have col := (h.column_l Z hw u rs xb xk ak (row x a xa)).mp xu
  exact (row x a xa y yk).mpr (hit a ag col)

end YesMetaZFC.SetTheory.InnerModel
