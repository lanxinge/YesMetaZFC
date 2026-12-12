import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeBuild
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax

/-! # 相对层内构造码的覆盖与可定义性

在背景中分离原层内已有推导的元素。这个集合对有限基和取迹闭合，且包含
上一层和它的元素，由宏后继的最小性推出覆盖。对同一份推导在原层中
验证，只需存在一个传递界和该界上的谓词迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_pc_coded_d / ra_pc_coded_m (ω A C x) in M using k :=
  ⟪∃ c, Ra_pc_local_d(ω, A, C, c, x)⟫

variable (k : M.Models KP) in
private set_predicate Ra_pc_stage_d / ra_pc_stage_m (ω A a) in M using k :=
  ⟪KP.ord0_sat_l(a) → ∀ C, Ja_value_d(A, a, C) → ∀ x ∈ C, Ra_pc_coded_d(ω, A, C, x)⟫

/-- 相对 Jensen 层的每个元素都有一份属于原层的实际构造推导。 -/
theorem ra_pc_cover_l (Z : M.Models ZF) {ω A a C : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (x : M.Domain) (hx : M.mem x C) :
    ∃ c, Ra_pc_local_d (ZF.modelsKP Z) ω A C c x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ρ : Env M 2 := ⟨fun i => [A, ω].get i, fun _ => A⟩
  let φ : UnarySchema 2 := { code := closedₛ ra_pc_stage_m (.bound 2) (.bound 1) .newest }
  have sat b : φ.denote ρ b ↔ Ra_pc_stage_d k ω A b := by
    simp only [φ, schema_read, ra_pc_stage_sat_l k]; rfl
  apply (sat a).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ a) oa C hC x hx
  intro a ih
  apply (sat a).mpr
  intro oa C hC x hx
  obtain_dep ⟨b, hb, V, hV, Y, hY, hxY⟩ := (ja_value_equation_l K hC x).mp hx
  have vC := ja_value_mem_l K hb hV hC
  have tr := ja_value_trans_l K hC
  have cl := ja_value_closed_l K oa hC
  let η : Env M 3 := ρ.push C
  let ψ : UnarySchema 3 := { code := closedₛ ra_pc_coded_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read t : ψ.denote η t ↔ Ra_pc_coded_d k ω A C t := by
    simp only [ψ, schema_read, ra_pc_coded_sat_l k]; rfl
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d Z ψ η C
  have memD t := (hD t).trans (and_congr_right fun _ => read t)
  have sub t (ht : M.mem t V) : M.mem t D := by
    obtain_dep ⟨c, h⟩ := (sat b).mp (ih b hb) (oa.mem hb) V hV t ht
    exact (memD t).mpr ⟨tr V vC t ht, c, h.mono_l (tr V vC)⟩
  have vD := (memD V).mpr ⟨vC, ra_pc_leaf_local_l Z hw oa hC (oa.mem hb) hV vC⟩
  have closed : Ra_closed_d A D := by
    constructor
    · intro f u v w hu hv hw' t val
      obtain_dep ⟨uC, c, hc⟩ := (memD u).mp hu
      obtain_dep ⟨vC, d, hd⟩ := (memD v).mp hv
      obtain_dep ⟨wC, e, he⟩ := (memD w).mp hw'
      exact (memD t).mpr ⟨cl.1 f u v w uC vC wC t val, ra_pc_apply_local_l Z hw oa hC f hc hd he val⟩
    · intro u hu v cut
      obtain_dep ⟨uC, c, hc⟩ := (memD u).mp hu
      exact (memD v).mpr ⟨cl.2 u uC v cut, ra_pc_cut_local_l Z hw oa hC hc cut⟩
  exact ((memD x).mp (ja_step_le_l K sub vD closed hY x hxY)).2

variable (k : M.Models KP) in
private set_predicate Ra_pc_matrix_d / ra_pc_matrix_m (D T c x) in M using k :=
  ⟪∃ F ∈ T, ∃ n ∈ T, ra_pc_cert_sat_l(D, F, T) ∧ Pc_at_d(F, n, c, x)⟫

private theorem ra_pc_matrix_delta_l {n} (D T c x : Term n) : (ra_pc_matrix_m D T c x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ra_pc_cert_delta_l ..) (pc_at_delta_l ..)))

private noncomputable def pr_pc_body_m : Formula 1 4 :=
  .conj (pr_cut_m (.bound 1) .newest) (pr_base_m (ra_pc_matrix_m .newest (.bound 1) (.bound 3) (.bound 2)))

noncomputable def pr_pc_m : Formula 1 2 := .existsE (.existsE pr_pc_body_m)

theorem pr_pc_closed_l : pr_pc_m.FreeClosed := by
  change pr_pc_body_m.FreeClosed
  exact ⟨pr_cut_closed_l _ _ rfl rfl, pr_base_closed_l _ (ra_pc_matrix_m_freeClosed _ _ _ _ rfl rfl rfl rfl)⟩

theorem pr_pc_sigma1_l : Pr_sigma1_d pr_pc_m :=
  .existsE (.existsE (.bounded (.conj (.cut ..) (.pure (ra_pc_matrix_delta_l ..)))))

/-- 原语法的相对求值式只读见证界上的谓词迹。 -/
theorem pr_pc_sat_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {s C A R : M.Domain} (hs : Spred_d I s C A R) (tr : M.TransitiveSet C) (cl : Ra_closed_d A C)
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2) :
    Formula.satisfies ρ pr_pc_m ↔ ∃ T, M.mem T C ∧ ∃ F n,
      Ra_pc_cert_d A F T ∧ Pc_at_d F n (ρ.bound 1).val (ρ.bound 0).val := by
  let k := ZF.modelsKP Z
  have body (T D : {x // M.mem x C}) : Formula.satisfies ((ρ.push T).push D) pr_pc_body_m ↔
      Ra_cut_d A T.val D.val ∧ Ra_pc_matrix_d D.val T.val (ρ.bound 1).val (ρ.bound 0).val := by
    rw [pr_pc_body_m, Formula.satisfies_conj_iff, pr_cut_term_sat_l I k hs tr,
      pr_base_sat_l I k hs tr _ _ (ra_pc_matrix_delta_l ..), ra_pc_matrix_sat_l k Z.1]
    rfl
  have ex : Formula.satisfies ρ pr_pc_m ↔ ∃ T D : {x // M.mem x C},
      Formula.satisfies ((ρ.push T).push D) pr_pc_body_m := by
    simp only [pr_pc_m, Formula.satisfies_exists_iff]
    rfl
  rw [ex]
  constructor
  · rintro ⟨T, D, h⟩
    obtain_dep ⟨cut, F, _, n, _, hf, h⟩ := (body T D).mp h
    exact ⟨T.val, T.property, F, n, ra_pc_congr_l Z hf (fun x hx =>
      ((ra_cut_iff_l.mp cut) x).trans (and_iff_right hx)), h⟩
  · rintro ⟨T, ht, F, n, hf, h⟩
    obtain_dep ⟨D, cut⟩ := ra_cut_exists_l k A T
    exact ⟨⟨T, ht⟩, ⟨D, cl.2 T ht D cut⟩, (body _ _).mpr ⟨cut, F, hf.graph, n, (hf.at_l h).1,
      ra_pc_congr_l Z hf (fun x hx => (((ra_cut_iff_l.mp cut) x).trans (and_iff_right hx)).symm), h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
