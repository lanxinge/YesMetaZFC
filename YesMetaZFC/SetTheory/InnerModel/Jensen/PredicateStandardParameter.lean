import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution

/-! # 相对 Jensen 层的第一标准参数

把首次分离失败的公式和原有限赋值包入一个有限序数参数。这样在第一投影上
仍定义同一个缺失子集。再在全部这样的有限序数参数中取降序字典序最小元。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_s1_p_subset_d / ra_s1_p_subset_m (ω c C ρ p D) in M using k, (kp_pair_l k) :=
  ⟪p ∈ C ∧ ∃ a n F r, ∃ i ∈ ω, ∃ e ∈ ω, num0_sat_l[0] (e) ∧ Ss1_formula_d(ω, a, n, F, r) ∧
    ∀ x, x ∈ D ↔ x ∈ ρ ∧ Ssk_wit_d(ω, c, C, p, a, i, e, x)⟫

variable (k : M.Models KP) in
set_predicate Ra_p1_candidate_d / ra_p1_candidate_m (ω c C ρ p) in M using k, (kp_pair_l k) :=
  ⟪Finite_d(ω, p) ∧ (∀ b ∈ p, KP.ord0_sat_l(b)) ∧ ∃ D, D ∉ C ∧ Ra_s1_p_subset_d(ω, c, C, ρ, p, D)⟫

variable (k : M.Models KP) in
set_predicate Ra_p1_d / ra_p1_m (ω c C ρ p) in M using k, k.1 :=
  ⟪Ra_pr1_d(ω, c, C, ρ) ∧ Ra_p1_candidate_d(ω, c, C, ρ, p) ∧
    ∀ q, Ra_p1_candidate_d(ω, c, C, ρ, q) → (Formula.satisfies_extensionalEq_iff_eq(p, q) ∨ Op_lt_d(p, q))⟫

/-- 保留原序数子集，只替换定义所用的全部集合参数。 -/
theorem ja_s1_one_param_l (Z : M.Models ZF) {ω A B α C c R β D : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B)) (sub : M.MemberSubset β C)
    (definable : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c C β D) :
    ∃ p, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω p ∧ (∀ b, M.mem b p → M.IsOrdinal b) ∧
      Ra_s1_p_subset_d (ZF.modelsKP Z) ω c C β p D := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨a, n, F, r, b, s, u, i, ha, bw, sf, hu, iw, spec⟩ := definable
  have sC := rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa hC).1 hu bw sf
  obtain_dep ⟨p, pC, fin, ord, read⟩ := ja_skp_ordinal_l Z hw oa hC hs same ha hu iw sC
  obtain_dep ⟨a', l, G, j, v, tag, num, compile⟩ := pr_s1_code_l I Z hw pr_skp_sigma1_l pr_skp_closed_l
  obtain_dep ⟨e, he, ew⟩ := hw.1.1
  have ee := num_unique_l Z.1 (num 0) (show Num_d 0 e from he)
  have ne : v 1 ≠ e := fun h => (by decide : (1 : Nat) ≠ 0)
    (num_injective_l k (num 1) (h.symm ▸ (show Num_d 0 e from he)))
  have emp := Structure.IsSequenceOfLength.empty I he
  have fe : M.IsSetFunctionFromTo I e e C := ⟨emp.2.1, emp.2.2, fun i hi => (he i hi).elim⟩
  obtain_dep ⟨f, fill, fn⟩ := senv_fill_exists_l I Z fe pC (ω := ω)
  have hp := (fill.2 (v 1) p).mpr ⟨num_mem_l Z.1 hw (num 1), .inr ⟨he (v 1), rfl⟩⟩
  have truth x (hx : M.mem x β) :
      Ssk_wit_d I ω c C p a' e e x ↔ Ssk_wit_d I ω c C u a i s x := by
    obtain_dep ⟨g, upd, gg⟩ := senv_update_exists_l I Z fn ew (sub x hx)
    let y : {z // M.mem z C} := ⟨x, sub x hx⟩
    let q : {z // M.mem z C} := ⟨p, pC⟩
    let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2 := ⟨Fin.cases y (fun _ => q), fun _ => y⟩
    have xe : M.PairMember I (v 0) x g := ee.symm ▸ (upd.2 e x).mpr (.inl ⟨rfl, rfl⟩)
    have qe := (upd.2 (v 1) p).mpr (.inr ⟨ne, hp⟩)
    have par : ∀ i, M.PairMember I (v i) (ρ.bound i).val g := Fin.cases xe (Fin.cases qe (fun i => Fin.elim0 i))
    exact (ssk_wit_decode_l I Z.1 ew fe fill upd).trans
      ((compile.sat_l I Z tag.1 hs tr gg ρ par).trans (read ρ rfl))
  exact ⟨p, fin, ord, pC, a', l, G, j, e, ew, e, ew, he, tag, fun x =>
    (spec x).trans (and_congr_right fun hx => (truth x hx).symm)⟩

/-- 第一投影及其第一标准参数均存在于相对 Jensen 层的真实内部语法上。 -/
theorem ja_p1_exists_l (Z : M.Models ZF) {ω A B α C c R : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B)) :
    ∃ ρ p, Ra_p1_d (ZF.modelsKP Z) ω c C ρ p ∧ M.MemberSubset ρ C := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  obtain_dep ⟨ρ, pr, sub⟩ := ra_pr1_exists_l Z hw hs tr
  have fail := pr.2.1
  obtain_dep ⟨D, no, hD⟩ := fail
  obtain_dep ⟨p, fin, ord, hp⟩ := ja_s1_one_param_l Z hw oa hC hs same sub hD
  obtain_dep ⟨δ, od, memδ⟩ := KP.ordinal_part_l k tr
  let φ : UnarySchema 4 := { code := closedₛ ra_p1_candidate_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let σ : Env M 4 := ⟨fun i => [ρ, C, c, ω].get i, fun _ => C⟩
  have sat p : φ.denote σ p ↔ Ra_p1_candidate_d k ω c C ρ p := by
    simp only [φ, schema_read]
    exact ra_p1_candidate_sat_l k k.1 ..
  obtain_dep ⟨P, hP⟩ := ZF.separation_exists_d Z φ σ C
  have mem p : M.mem p P ↔ Ra_p1_candidate_d k ω c C ρ p :=
    ((hP p).trans (and_congr_right fun _ => sat p)).trans
      ⟨And.right, fun h => ⟨h.2.2.elim (fun _ h => h.2.1), h⟩⟩
  have h₀ := (mem p).mpr ⟨fin, ord, D, no, hp⟩
  obtain_dep ⟨p₁, h₁, least⟩ := op_least_l Z I hw od ⟨p, h₀⟩ (fun q hq => by
    obtain_dep ⟨hfin, ho, D, _, qD⟩ := (mem q).mp hq
    exact ⟨hfin, fun y hy => (memδ y).mpr ⟨tr q qD.1 y hy, ho y hy⟩⟩)
  exact ⟨ρ, p₁, ⟨pr, (mem p₁).mp h₁, fun q hq => least q ((mem q).mpr hq)⟩, sub⟩

theorem Ra_p1_d.unique_l (Z : M.Models ZF) {ω c C ρ σ p q : M.Domain} (tr : M.TransitiveSet C)
    (h : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p) (g : Ra_p1_d (ZF.modelsKP Z) ω c C σ q) :
    ρ = σ ∧ p = q := by
  let k := ZF.modelsKP Z
  have eq := h.1.unique_l k g.1
  subst σ
  refine ⟨rfl, ?_⟩
  rcases h.2.2 q g.2.1 with eq | pq
  · exact eq
  rcases g.2.2 p h.2.1 with eq | qp
  · exact eq.symm
  obtain_dep ⟨δ, od, memδ⟩ := KP.ordinal_part_l k tr
  have sub {p} (hp : Ra_p1_candidate_d k ω c C ρ p) : M.MemberSubset p δ := by
    obtain_dep ⟨_, ord, D, _, pp⟩ := hp
    exact fun b hb => (memδ b).mpr ⟨tr p pp.1 b hb, ord b hb⟩
  exact (Op_lt_d.irrefl_l (pq.trans_l k od (sub g.2.1) (sub h.2.1) qp)).elim

end YesMetaZFC.SetTheory.InnerModel
