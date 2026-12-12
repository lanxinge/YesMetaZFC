import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 第一核上的主码回读

投影以下的序数生成一个传递的 rudimentary 闭包，它逐点被逆坍塌固定。
原生内部公式码和低序数赋值都在这个闭包内，同一层内 Σ₁ 真值式因而搬运整张主码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theorem Ra_c1_d.fixed_rud_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (tr : M.TransitiveSet ρ)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) :
    ∃ T, Rd_closed_d T ∧ M.MemberSubset ρ T ∧ ∀ x, M.mem x T → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x j := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨U, β, L, seed, ob, order, hull⟩ := h.hull
  have pH := hull.1 p ((seed p).mpr (.inr rfl))
  have hH := hull.2.1.rud_l Z hw oa hC ob order hs pH
  have sub : M.MemberSubset ρ H := fun x hx => hull.1 x ((seed x).mpr (.inl hx))
  obtain ⟨T, hT⟩ := rd_closure_exists_l K ρ
  have closure := rd_closure_spec_l K hT
  have tH := closure.2.2 H hH sub
  obtain_dep ⟨F, iso, inv, _⟩ := h.collapse
  refine ⟨T, closure.1, closure.2.1, fun x hx => ?_⟩
  obtain_dep ⟨y, _, xy⟩ := iso.function.2.1 x (tH x hx)
  have v := iso.toMc_map_d.canonical_l K (ja_value_trans_l K h.level.2.1) xy
  have e := mc_fixed_transitive_l K (rd_closure_transitive_l K tr hT) tH hx v
  exact (inv x x).mpr (e.symm ▸ xy)

/-- 换成标准参数的坍塌原像后，投影下任何原生 Σ₁ 查询在第一核中真值相同。 -/
theorem Ra_c1_d.truth_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ u d S, Spred_d I d B D S ∧ M.PairMember I u p j ∧
      ∀ {x a n F r i e s}, M.mem x ρ → Ss1_formula_d I ω a n F r → M.mem i ω → M.mem e ω →
        M.IsSetFunctionFromTo I s e ρ → (Ssk_wit_d I ω d B u a i s x ↔ Ssk_wit_d I ω c C p a i s x) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨T, cl, inc, fixed⟩ := h.fixed_rud_l Z hw oa hC hs hρ.1.transitive
  have nt : M.MemberSubset ω T := fun x hx => inc x (ja_pr1_omega_l Z hw oa hC hρ x hx)
  obtain_dep ⟨U, β, L, seed, ob, order, hull⟩ := h.hull
  obtain_dep ⟨u, _, pu⟩ := h.range.2 p (hull.1 p ((seed p).mpr (.inr rfl)))
  obtain_dep ⟨d, S, c', R', hS, hR, emb⟩ := h.embedding
  obtain ⟨ec, er⟩ := spred_unique_l I Z.1 hR hs
  subst c'
  subst R'
  refine ⟨u, d, S, hS, pu, fun {x a n F r i e s} xr ha iw ew fn => ?_⟩
  have xT := inc x xr
  have aT := rd_sformula_mem_l Z hw cl nt ha.1
  have iT := nt i iw
  have sT := rd_finite_seq_mem_l Z hw cl xT ew (fn.mono_target_l I inc)
  exact emb.native_truth_l Z hw h.level.1 oa h.level.2.1 hC hS hs
    (fixed x xT) pu (fixed a aT) (fixed i iT) (fixed s sT) ha iw

/-- 第一核用坍塌参数读出的整张主码就是原主码，包括全部非标准有限赋值。 -/
theorem Ra_c1_d.master_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b Q : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) (hQ : Ra_mc_d (ZF.modelsKP Z) ω c C ρ p Q) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ u d S, Spred_d I d B D S ∧ M.PairMember I u p j ∧ Ra_mc_d (ZF.modelsKP Z) ω d B ρ u Q := by
  obtain_dep ⟨u, d, S, hS, up, read⟩ := h.truth_l Z hw oa hC hs hρ
  refine ⟨u, d, S, hS, up, fun q => (hQ q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, t, j, s, tag, key, xr, ⟨e, ew, fn⟩, z, i, a, n, F, r, iw, idx, num, ha, truth⟩
    exact ⟨x, t, j, s, tag, key, xr, ⟨e, ew, fn⟩, z, i, a, n, F, r, iw, idx, num, ha, (read xr ha iw ew fn).mpr truth⟩
  · rintro ⟨x, t, j, s, tag, key, xr, ⟨e, ew, fn⟩, z, i, a, n, F, r, iw, idx, num, ha, truth⟩
    exact ⟨x, t, j, s, tag, key, xr, ⟨e, ew, fn⟩, z, i, a, n, F, r, iw, idx, num, ha, (read xr ha iw ew fn).mp truth⟩

end YesMetaZFC.SetTheory.InnerModel
