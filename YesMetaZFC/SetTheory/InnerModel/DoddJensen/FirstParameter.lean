import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreSoundness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumCardinal

/-! # 单测度结构的第一标准参数

取最小参数时，允许从第一投影下取任意内部有限个序数作为额外实参。
有限序数集作为一个参数传入，按降序字典序比较。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_p1_candidate_d / dj_p1_candidate_m (ω c X ρ p) in M using k, (kp_pair_l k) :=
  ⟪p ∈ X ∧ Finite_d(ω, p) ∧ (∀ b ∈ p, KP.ord0_sat_l(b)) ∧
    ∃ D, D ∉ X ∧ ∃ a n F r, ∃ i ∈ ω, ∃ b ∈ ω, ∃ s,
      Ss1_formula_d(ω, a, n, F, r) ∧ Formula.satisfies_isFunctionFromTo_iff(s, b, ρ) ∧
      ∀ x, x ∈ D ↔ x ∈ ρ ∧ Ssk_wit_d(ω, c, X, p, a, i, s, x)⟫

variable (k : M.Models KP) in
set_predicate Dj_p1_d / dj_p1_m (ω c X ρ p) in M using k, k.1 :=
  ⟪Ra_pr1_d(ω, c, X, ρ) ∧ Dj_p1_candidate_d(ω, c, X, ρ, p) ∧
    ∀ q, Dj_p1_candidate_d(ω, c, X, ρ, q) → (Formula.satisfies_extensionalEq_iff_eq(p, q) ∨ Op_lt_d(p, q))⟫

/-- 在第一投影以下的序数可以自由用作实参时，最小有限序数参数仍由原定义取到。 -/
theorem ja_dj_p1_exists_l (Z : M.Models ZF) {ω A B α C c R : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B)) :
    ∃ ρ p, Dj_p1_d (ZF.modelsKP Z) ω c C ρ p ∧ M.MemberSubset ρ C := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  obtain_dep ⟨ρ, pr, sub⟩ := ra_pr1_exists_l Z hw hs tr
  have fail := pr.2.1
  obtain_dep ⟨D, no, hD⟩ := fail
  obtain_dep ⟨p, fin, ord, hp⟩ := ja_s1_one_param_l Z hw oa hC hs same sub hD
  obtain_dep ⟨pC, a, n, F, r, i, iw, e, ew, he, ha, spec⟩ := hp
  have emp := Structure.IsSequenceOfLength.empty I he
  have fe : M.IsSetFunctionFromTo I e e ρ := ⟨emp.2.1, emp.2.2, fun j hj => (he j hj).elim⟩
  have witness : Dj_p1_candidate_d k ω c C ρ p := ⟨pC, fin, ord, D, no, a, n, F, r, i, iw, e, ew, e, ha, fe, spec⟩
  obtain_dep ⟨δ, od, memδ⟩ := KP.ordinal_part_l k tr
  let φ : UnarySchema 4 := { code := closedₛ dj_p1_candidate_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let σ : Env M 4 := ⟨fun i => [ρ, C, c, ω].get i, fun _ => C⟩
  have sat q : φ.denote σ q ↔ Dj_p1_candidate_d k ω c C ρ q := by
    simp only [φ, schema_read]
    exact dj_p1_candidate_sat_l k k.1 ..
  obtain_dep ⟨Q, hQ⟩ := ZF.separation_exists_d Z φ σ C
  have mem q : M.mem q Q ↔ Dj_p1_candidate_d k ω c C ρ q :=
    ((hQ q).trans (and_congr_right fun _ => sat q)).trans ⟨And.right, fun h => ⟨h.1, h⟩⟩
  obtain_dep ⟨p₁, pQ, least⟩ := op_least_l Z I hw od ⟨p, (mem p).mpr witness⟩ (fun q hq => by
    have w := (mem q).mp hq
    exact ⟨w.2.1, fun y hy => (memδ y).mpr ⟨tr q w.1 y hy, w.2.2.1 y hy⟩⟩)
  exact ⟨ρ, p₁, ⟨pr, (mem p₁).mp pQ, fun q hq => least q ((mem q).mpr hq)⟩, sub⟩

theorem Dj_p1_d.unique_l (Z : M.Models ZF) {ω c C ρ σ p q : M.Domain} (tr : M.TransitiveSet C)
    (h : Dj_p1_d (ZF.modelsKP Z) ω c C ρ p) (g : Dj_p1_d (ZF.modelsKP Z) ω c C σ q) :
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
  have sub {p} (hp : Dj_p1_candidate_d k ω c C ρ p) : M.MemberSubset p δ :=
    fun b hb => (memδ b).mpr ⟨tr p hp.1 b hb, hp.2.2.1 b hb⟩
  exact (Op_lt_d.irrefl_l (pq.trans_l k od (sub g.2.1) (sub h.2.1) qp)).elim

/-- 直接从实际单测度阶段取得它的第一投影、第一标准参数和结构码。 -/
theorem Dj_stage_d.p1_l (Z : M.Models ZF) {ω D X U : M.Domain} (hw : M.IsOmega ω) (h : Dj_stage_d D X U) :
    ∃ c A R ρ p, Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R ∧
      Dj_p1_d (ZF.modelsKP Z) ω c X ρ p ∧ M.MemberSubset ρ X := by
  obtain_dep ⟨α, oa, hX⟩ := h.level
  obtain_dep ⟨c, A, R, model⟩ := dj_stage_model_exists_l Z h
  obtain_dep ⟨ρ, p, hp, sub⟩ := ja_dj_p1_exists_l Z hw oa hX model.2
    (fun x hx => (((ra_cut_iff_l.mp model.1) x).trans (and_iff_right hx)).symm)
  exact ⟨c, A, R, ρ, p, model, hp, sub⟩

theorem Dj_p1_d.master_l (Z : M.Models ZF) {ω A α c C ρ p : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (sub : M.MemberSubset ρ C)
    (h : Dj_p1_d (ZF.modelsKP Z) ω c C ρ p) :
    ∃ Q, Ra_mc_d (ZF.modelsKP Z) ω c C ρ p Q ∧ ¬ M.mem Q C := by
  obtain_dep ⟨Q, hQ⟩ := ra_mc_exists_l Z (c := c) (C := C) (ρ := ρ) (p := p) hw
  refine ⟨Q, hQ, fun qC => ?_⟩
  obtain_dep ⟨pC, _, _, D, no, a, n, F, r, i, iw, b, bw, s, ha, hs, spec⟩ := h.2.1
  exact no (hQ.subset_mem_l Z hw oa hC pC sub qC bw hs iw ha spec)

/-- 实际单测度阶段的第一主码及其缺失性。 -/
theorem Dj_stage_d.master_l (Z : M.Models ZF) {ω D X U : M.Domain} (hw : M.IsOmega ω) (h : Dj_stage_d D X U) :
    ∃ c A R ρ p Q, Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R ∧
      Dj_p1_d (ZF.modelsKP Z) ω c X ρ p ∧ M.MemberSubset ρ X ∧
      Ra_mc_d (ZF.modelsKP Z) ω c X ρ p Q ∧ ¬ M.mem Q X := by
  obtain_dep ⟨α, oa, hX⟩ := h.level
  obtain_dep ⟨c, A, R, ρ, p, model, hp, sub⟩ := h.p1_l Z hw
  obtain_dep ⟨Q, hQ, no⟩ := hp.master_l Z hw oa hX sub
  exact ⟨c, A, R, ρ, p, Q, model, hp, sub, hQ, no⟩

/-- 单测度阶段沿自身的谓词迹生成并坍塌第一规范 Skolem 壳。 -/
theorem Dj_stage_d.core_l (Z : M.Models ZF) {ω D X U : M.Domain} (hw : M.IsOmega ω) (h : Dj_stage_d D X U) :
    ∃ α c A R ρ p H B E j b, M.IsOrdinal α ∧ Ja_value_d A α X ∧
      Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R ∧ Dj_p1_d (ZF.modelsKP Z) ω c X ρ p ∧
      Ra_c1_d (ZF.modelsKP Z) ω A α X ρ p H B E j b := by
  obtain_dep ⟨α, oa, hX⟩ := h.level
  obtain_dep ⟨c, A, R, ρ, p, model, hp, sub⟩ := h.p1_l Z hw
  have hX' := ja_value_congr_l (ZF.models_kpi_l Z) oa hX
    (fun x hx => (((ra_cut_iff_l.mp model.1) x).trans (and_iff_right hx)).symm)
  obtain_dep ⟨H, B, E, j, b, core⟩ := ra_c1_exists_l Z hw oa hX' model.2 hp.1.1.transitive sub hp.2.1.1
  exact ⟨α, c, A, R, ρ, p, H, B, E, j, b, oa, hX', model, hp, core⟩

/-- 由同一实际单测度阶段取得第一主码结构，载体的序数高度恰为第一投影。 -/
theorem Dj_stage_d.reduct_l (Z : M.Models ZF) {ω D X U : M.Domain} (hw : M.IsOmega ω) (h : Dj_stage_d D X U) :
    ∃ α c A R ρ p β B Q d S, M.IsOrdinal α ∧ Ja_value_d A α X ∧
      Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R ∧ Dj_p1_d (ZF.modelsKP Z) ω c X ρ p ∧
      Ra_r1_d (ZF.modelsKP Z) ω A α c X ρ p β B Q d S ∧ ¬ M.mem Q X := by
  obtain_dep ⟨α, oa, hX⟩ := h.level
  obtain_dep ⟨c, A, R, ρ, p, model, hp, sub⟩ := h.p1_l Z hw
  have hX' := ja_value_congr_l (ZF.models_kpi_l Z) oa hX
    (fun x hx => (((ra_cut_iff_l.mp model.1) x).trans (and_iff_right hx)).symm)
  obtain_dep ⟨Q, hQ, no⟩ := hp.master_l Z hw oa hX' sub
  obtain_dep ⟨β, B, d, S, hR⟩ := ra_r1_exists_l Z hw oa hX' sub hp.1 hQ
  exact ⟨α, c, A, R, ρ, p, β, B, Q, d, S, oa, hX', model, hp, hR, no⟩

/-- 可接受的单测度阶段自身给出第一主码、归约载体和向下延拓所需的列截面。 -/
theorem Dj_stage_d.acceptable_reduct_l (Z : M.Models ZF) {ω D X U a : M.Domain}
    (hw : M.IsOmega ω) (h : Dj_stage_d D X U) (oa : M.IsOrdinal a) (hX : Ja_value_d U a X)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) U a) :
    let k := ZF.modelsKP Z
    ∃ c A R ρ p β B Q d S, Ja_value_d A a X ∧ Dj_stage_model_d (kp_pair_l k) X U c A R ∧
      Dj_p1_d k ω c X ρ p ∧ Ra_r1_d k ω A a c X ρ p β B Q d S ∧ ¬ M.mem Q X ∧ Ra_column_amen_d B Q ρ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨α,c,A,R,ρ,p,β,B,Q,d,S,oα,hA,model,hp,red,no⟩ := h.reduct_l Z hw
  have same x (hx : M.mem x X) := ((ra_cut_iff_l.mp model.1 x).trans (and_iff_right hx)).symm
  have hA' := ja_value_congr_l K oa hX same
  have eq : a = α := by
    rcases KP.ordinal_trichotomy_l k oa oα with eq | lt | lt
    · exact eq
    · exact (KP.mem_irrefl_d k X (ja_value_mem_l K lt hA' hA)).elim
    · exact (KP.mem_irrefl_d k X (ja_value_mem_l K lt hA hA')).elim
  subst α
  have accA := acc.congr_l Z oa hX same
  exact ⟨c,A,R,ρ,p,β,B,Q,d,S,hA,model,hp,red,no,
    red.column_amen_l Z hw oa hA model.2 hp.1 accA hp.2.1.1⟩

/-- 允许投影下的有限序数实参时，同一个缺失子集仍强制纯 J 的第一核逐点固定。 -/
theorem Dj_p1_d.empty_sound_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (empty : ∀ x, ¬ M.mem x A)
    (hp : Dj_p1_d (ZF.modelsKP Z) ω c C ρ p) (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) :
    b = α ∧ B = C ∧ D = A ∧ H = C ∧ (∀ x, M.mem x C → Rd_entry_d x x j) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨_, fin, ord, W, no, a, n, F, r, i, iw, e, ew, s, ha, fn, spec⟩ := hp.2.1
  obtain ⟨be, ce⟩ := h.empty_height_of_missing_l Z hw oa hC hs empty hp.1 no ha iw ew fn spec
  have de := h.empty_mark_l k empty
  subst B
  subst D
  have pp : Rd_entry_d p p j := by
    obtain_dep ⟨u, d, S, hS, up, fu, ou, le, read⟩ := h.parameter_preimage_l Z hw oa hC hs hp.1 fin ord
    rcases le with rfl | lt
    · exact up
    obtain ⟨dc, sr⟩ := spred_unique_l I Z.1 hS hs
    subst d
    subst S
    have q : Dj_p1_candidate_d k ω c C ρ u := ⟨h.range.1.1.input_mem_of_pairMember up, fu, ou,
      W, no, a, n, F, r, i, iw, e, ew, s, ha, fn, fun x => (spec x).trans
        (and_congr_right fun xr => (read xr ha iw ew fn).symm)⟩
    rcases hp.2.2 u q with eq | gt
    · exact eq.symm ▸ up
    · exact (lt.asymm_l k ord gt).elim
  exact ⟨be, rfl, rfl, h.self_sound_l Z hw oa hC hs hp.1 pp⟩

/-- 纯层直接由 Mitchell 的第一标准参数生成，无需另给投影或壳。 -/
theorem ja_dj_empty_sound_l (Z : M.Models ZF) {ω A α c C R : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (empty : ∀ x, ¬ M.mem x A) :
    ∃ ρ p j, Dj_p1_d (ZF.modelsKP Z) ω c C ρ p ∧ Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p C C A j α ∧
      (∀ x, M.mem x C → Rd_entry_d x x j) := by
  obtain_dep ⟨ρ, p, hp, sub⟩ := ja_dj_p1_exists_l Z hw oa hC hs (fun _ _ => Iff.rfl)
  obtain_dep ⟨H, B, D, j, b, h⟩ := ra_c1_exists_l Z hw oa hC hs hp.1.1.transitive sub hp.2.1.1
  obtain ⟨rfl, rfl, rfl, rfl, fix⟩ := hp.empty_sound_l Z hw oa hC hs empty h
  exact ⟨ρ, p, j, hp, h, fix⟩

end YesMetaZFC.SetTheory.InnerModel
