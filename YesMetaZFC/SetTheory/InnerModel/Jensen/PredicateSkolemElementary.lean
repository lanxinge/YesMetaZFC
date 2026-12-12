import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTarski

/-! # 规范 Skolem 壳的 Σ₁ 初等性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 真正的内部赋值将每个外部写下的 Σ₁ 见证问题交给同一规范选择图。 -/
theorem Ra_sw_closed_d.host_witness_l (Z : M.Models ZF) {ω A B α β c C R L H u : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β)
    (hL : Ra_order_value_d A β C L) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B)) (h : Ra_sw_closed_d (ZF.modelsKP Z) ω A C L H)
    (hu : M.mem u H) {d} {p : Formula 1 (d+1)} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (inside : ∀ j, M.mem (ρ.bound j).val H)
    (ex : ∃ x : {y // M.mem y C}, Formula.satisfies (ρ.push x) p) :
    ∃ x : {y // M.mem y C}, M.mem x.val H ∧ Formula.satisfies (ρ.push x) p := by
  obtain_dep ⟨a, n, F, r, i, b, s, ha, iw, bw, fs, read⟩ :=
    pr_s1_query_l Z hw hs (ja_value_trans_l (ZF.models_kpi_l Z) hC) h.1 hu hp cp ρ inside
  obtain_dep ⟨y, hy, sat⟩ := h.witness_l Z hw oa hC ob hL hs same hu ha iw bw fs
    (ex.elim fun x q => ⟨x.val, x.property, (read x).mpr q⟩)
  exact ⟨⟨y, h.1 y hy⟩, hy, (read ⟨y, h.1 y hy⟩).mp sat⟩

/-- 有限基的唯一输出由同一规范见证函数回拉到闭壳。 -/
theorem Ra_sw_closed_d.rud_l (Z : M.Models ZF) {ω A α β c C R L H u : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β)
    (hL : Ra_order_value_d A β C L) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (h : Ra_sw_closed_d (ZF.modelsKP Z) ω A C L H) (hu : M.mem u H) : Rd_closed_d H := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  intro f x y z hx hy hz w val
  have xC := h.1 x hx
  have yC := h.1 y hy
  have zC := h.1 z hz
  have wC := cl f x y z xC yC zC w val
  let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 3 :=
    ⟨Fin.cases ⟨x, xC⟩ (Fin.cases ⟨y, yC⟩ (fun _ => ⟨z, zC⟩)), fun _ => ⟨x, xC⟩⟩
  let q := (jc_rud_s f).code.erase
  have read (t : {y // M.mem y C}) : Formula.satisfies (ρ.push t) (pr_base_m q) ↔ Rd_fun_d f x y z t.val := by
    rw [pr_base_sat_l I k hs tr _ _ (jc_rud_s f).delta0]
    simp only [jc_rud_s, schema_read, rd_graph_sat_l k]
    rfl
  obtain_dep ⟨t, th, sat⟩ := h.host_witness_l Z hw oa hC ob hL hs (fun _ _ => Iff.rfl) hu
    (.bounded (.pure (jc_rud_s f).delta0)) (pr_base_closed_l q (jc_rud_s f).code.closed) ρ
    (Fin.cases hx (Fin.cases hy (fun _ => hz))) ⟨⟨w, wC⟩, (read ⟨w, wC⟩).mpr val⟩
  exact rd_fun_unique_l Z.1 ((read t).mp sat) val ▸ th

/-- 规范闭壳的有界式用成员见证反射，外层存在量词再用同一张图选取见证。 -/
theorem Ra_sw_closed_d.elementary_l (Z : M.Models ZF) {ω A B α β c C R L H u d S : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β)
    (hL : Ra_order_value_d A β C L) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B)) (h : Ra_sw_closed_d (ZF.modelsKP Z) ω A C L H)
    (hu : M.mem u H) (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d C R H S) :
    Spred_s1sub_d (kp_pair_l (ZF.modelsKP Z)) sub := by
  exact spred_s1sub_of_witness_l (ZF.modelsKP Z) hs sub
    (h.host_witness_l Z hw oa hC ob hL hs same hu)

/-- 最小壳的实际逆坍塌是回到原相对层的 Σ₁ 初等嵌入。 -/
theorem Ra_sw_hull_d.collapse_l (Z : M.Models ZF) {ω A α β c C R L T H u : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β)
    (hL : Ra_order_value_d A β C L) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (h : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H) (hu : M.mem u T) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ B D F j b, M.IsOrdinal b ∧ Ja_value_d D b B ∧ M.MemberSubset b α ∧
      Mc_iso_d H B F ∧ Spred_s1_emb_d I B D C A j ∧ M.IsSetBijectionFromTo I j B H ∧
      (∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F) ∧
      ∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have inH := h.1 u hu
  obtain_dep ⟨d, S, sub⟩ := smdl_substructure_l I Z hs.1 h.2.1.1 ⟨u, inH⟩
  exact ra_sigma1_hull_collapse_l Z hw oa hC hs sub
    (h.2.1.elementary_l Z hw oa hC ob hL hs (fun _ _ => Iff.rfl) inH sub)

end YesMetaZFC.SetTheory.InnerModel
