import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreHeight
import YesMetaZFC.SetTheory.Collapse.OrdinalParameter

/-! # 第一标准参数在纯 J 上的固定性

逆坍塌的参数原像定义同一个缺失子集。纯 J 的第一核保持原层高度，因而这个
原像可以与原层的最小参数直接比较。坍塌在有限序数参数上只会降低字典序，
最小性于是强制两者相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 坍塌参数具有真实的原像顺序界，并保留所有低序数参数的查询。 -/
theorem Ra_c1_d.parameter_preimage_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω p)
    (ord : ∀ x, M.mem x p → M.IsOrdinal x) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ u d S, Spred_d I d B D S ∧ M.PairMember I u p j ∧ Finite_d I ω u ∧ (∀ x, M.mem x u → M.IsOrdinal x) ∧
      (u = p ∨ Op_lt_d u p) ∧ ∀ {x a n F r i e s}, M.mem x ρ → Ss1_formula_d I ω a n F r → M.mem i ω → M.mem e ω →
        M.IsSetFunctionFromTo I s e ρ → (Ssk_wit_d I ω d B u a i s x ↔ Ssk_wit_d I ω c C p a i s x) := by
  obtain_dep ⟨u, d, S, hS, up, read⟩ := h.truth_l Z hw oa hC hs hρ
  obtain_dep ⟨F, iso, inv, _⟩ := h.collapse
  obtain ⟨fu, ou, le⟩ := iso.ordinal_parameter_l Z hw (ja_value_trans_l (ZF.models_kpi_l Z) h.level.2.1)
    ((inv p u).mp up) fin ord
  exact ⟨u, d, S, hS, up, fu, ou, le, read⟩

theorem Ra_c1_d.empty_p1_fixed_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (empty : ∀ x, ¬ M.mem x A)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p) (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) :
    Rd_entry_d p p j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain ⟨_, be⟩ := h.empty_height_l Z hw oa hC hs empty hp
  have de := h.empty_mark_l k empty
  subst B
  subst D
  obtain_dep ⟨fin, ord, W, no, _, a, n, F, r, i, iw, e, ew, he, ha, spec⟩ := hp.2.1
  obtain_dep ⟨u, d, S, hS, up, fu, ou, le, read⟩ := h.parameter_preimage_l Z hw oa hC hs hp.1 fin ord
  rcases le with rfl | lt
  · exact up
  obtain ⟨dc, sr⟩ := spred_unique_l I Z.1 hS hs
  subst d
  subst S
  have emp := Structure.IsSequenceOfLength.empty I he
  have fn : M.IsSetFunctionFromTo I e e ρ := ⟨emp.2.1, emp.2.2, fun x hx => (he x hx).elim⟩
  have q : Ra_p1_candidate_d k ω c C ρ u := ⟨fu, ou, W, no, h.range.1.1.input_mem_of_pairMember up,
    a, n, F, r, i, iw, e, ew, he, ha, fun x => (spec x).trans (and_congr_right fun xr => (read xr ha iw ew fn).symm)⟩
  rcases hp.2.2 u q with eq | gt
  · exact eq.symm ▸ up
  · exact (lt.asymm_l k ord gt).elim

end YesMetaZFC.SetTheory.InnerModel
