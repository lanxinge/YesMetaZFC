import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteParam

/-! # 主码对规范 Skolem 名字的查询

名字使用第一标准参数作默认赋值，原公式及赋值可以有任意内部有限长度。
绑定返回变量产生存在性查询。查询所用的对角边在归约载体内有明确的记录。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem Ra_r1_d.native_query_l (Z : M.Models ZF)
    {ω A α c C ρ p β B Q d R a n F r i b s e : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (iw : M.mem i ω) (bw : M.mem b ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b ρ) (er : M.mem e ρ) :
    ∃ q, M.mem q B ∧ (Rd_entry_d q q R ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a i s e) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨z, hz⟩ := sc_num_exists_l I Z hw ha.1
  have zw := sc_num_natural_l I Z hw hz
  obtain_dep ⟨j, hj⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals k z zw) (hw.members_areOrdinals k i iw)
  obtain_dep ⟨t, key⟩ := I.total j s
  obtain_dep ⟨q, tag⟩ := I.total e t
  exact ⟨q, h.query_l Z hw er key tag bw fn iw hj hz ha⟩

/-- 固定标准参数作为默认槽后，低序数实参上的相对 Σ₁ 式可由主码读回。 -/
theorem Ra_r1_d.default_query_l (Z : M.Models ZF)
    {ω A A' α c C ρ p β B Q d R S e : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A' S) (tr : M.TransitiveSet C)
    (pC : M.mem p C) (er : M.mem e ρ) {m} {φ : Formula 1 (m+2)} (sp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hs.1.2.1) (m+1))
    (low : ∀ j : Fin m, M.mem (η.bound j.castSucc).val ρ) (last : (η.bound (Fin.last m)).val = p) :
    ∃ q, M.mem q B ∧ (Rd_entry_d q q R ↔ Formula.satisfies
      (η.push ⟨e, h.initial e ((h.height e).mp er).1⟩) φ) := by
  have sub : M.MemberSubset ρ C := fun x hx => h.initial x ((h.height x).mp hx).1
  obtain_dep ⟨a, n, F, r, i, b, s, ha, iw, bw, fn, read⟩ :=
    pr_s1_default_query_l Z hw hs tr sub pC er sp cp η low last
  obtain_dep ⟨q, qB, qr⟩ := h.native_query_l Z hw ha iw bw fn er
  exact ⟨q, qB, qr.trans (read ⟨e, sub e er⟩)⟩

/-- 有限低序数集同样可作实参，实际主码行只保存它的序数枚举。 -/
theorem Ra_r1_d.finite_query_l (Z : M.Models ZF)
    {ω A A' α c C ρ p β B Q d R S P : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A' S) (tr : M.TransitiveSet C)
    (pC : M.mem p C) (pB : M.mem P B) (lim : M.IsLimitOrdinal ρ)
    (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (sub : M.MemberSubset P ρ)
    {φ : Formula 1 2} (sp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    ∃ q, M.mem q B ∧ (Rd_entry_d q q R ↔ Formula.satisfies
      (⟨Fin.cases ⟨P, h.initial P pB⟩ (fun _ => ⟨p, pC⟩), fun _ => ⟨p, pC⟩⟩ :
        Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hs.1.2.1) 2) φ) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have un : M.IsUnionOf ρ ρ := fun x => ⟨lim.2.2 x, fun ⟨b, br, xb⟩ => lim.1.transitive b br x xb⟩
  obtain_dep ⟨b, br, hb⟩ := ZF.finite_union_bound_l I Z hw lim.1 un lim.2.1 fin sub
  obtain_dep ⟨k, kw, le⟩ := fin
  obtain_dep ⟨n, s, nw, _, bij⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) kw le
  obtain_dep ⟨a, m, G, r, ha, read⟩ := pr_s1_finite_param_l I Z hw nw bij.1.1 bij.2 hb sp cp
  obtain_dep ⟨q, qB, qr⟩ := h.native_query_l Z hw ha nw nw (bij.1.1.mono_target_l I sub) br
  exact ⟨q, qB, qr.trans (read hs tr pC (h.initial P pB) (h.initial b ((h.height b).mp br).1))⟩

/-- 对任意内部有限名字，主码的一条对角边判定规范 Skolem 偏函数是否有值。 -/
theorem Ra_r1_d.name_dom_l (Z : M.Models ZF)
    {ω A A' α c C ρ p β B Q d R S γ L a n F r i b s e : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A' S)
    (same : ∀ x, M.mem x C → (M.mem x A ↔ M.mem x A'))
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L) (pC : M.mem p C) (er : M.mem e ρ)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (iw : M.mem i ω) (bw : M.mem b ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b ρ) :
    ∃ q, M.mem q B ∧ (Rd_entry_d q q R ↔ ∃ x, M.mem x C ∧ Ra_sw_val_d (ZF.modelsKP Z) A C L p a i s x) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have sub : M.MemberSubset ρ C := fun x hx => h.initial x ((h.height x).mp hx).1
  have fn' := fn.mono_target_l I sub
  obtain_dep ⟨a', m, G, t, h', read⟩ := ss1_witness_close_l I Z hw ha iw
  obtain_dep ⟨q, qB, qr⟩ := h.native_query_l Z hw h' iw bw fn er
  have aC := ja_sformula_mem_l Z hw oa hC pC ha.1
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have iC := ja_natural_mem_l Z hC pC ((nat i).mp ((hw'.eq_l Z.1 hw).symm ▸ iw))
  have sC := rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa hC).1 pC bw fn'
  let ρ₀ : Env (smdl_structure_l I (R := S) hs.1.2.1) 4 :=
    ⟨fun j => [⟨p, pC⟩, ⟨a, aC⟩, ⟨i, iC⟩, ⟨s, sC⟩].get j, fun _ => ⟨p, pC⟩⟩
  have sk := ja_skw_l Z hw oa hC hs same ρ₀ ha iw
  have val (x : {y // M.mem y C}) : Formula.satisfies (ρ₀.push x) pr_skw_m ↔ Ra_sw_val_d k A C L p a i s x.val :=
    pr_skw_read_l Z oa hC og hL hs same (ρ₀.push x)
  refine ⟨q, qB, (qr.trans (read hs pC bw fn' (sub e er))).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, xC, hx⟩
    obtain_dep ⟨y, hy, _⟩ := sk.2 ⟨⟨x, xC⟩, hx⟩
    exact ⟨y.val, y.property, (val y).mp hy⟩
  · rintro ⟨x, xC, hx⟩
    exact ⟨x, xC, sk.1 ⟨x, xC⟩ ((val ⟨x, xC⟩).mpr hx)⟩

end YesMetaZFC.SetTheory.InnerModel
