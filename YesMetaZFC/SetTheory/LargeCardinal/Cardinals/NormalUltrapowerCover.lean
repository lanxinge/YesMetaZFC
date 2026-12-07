import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLow
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLos
import YesMetaZFC.SetTheory.InaccessibleEnumeration

/-! # 普通正规超幂的真实低秩幂集覆盖

先构造 Vκ 的传递种子。任意商内子集由其实际代表 f 反向解码为
{x∈Vκ : {ξ : x∈f(ξ)}∈U}，地面分离使这个迹是真实集合。
因此地面与超幂的全部低秩子集对应，不将跨类型字面相等作为前提。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)
local_alias "NZ" => ZFC.models_zf_l (nu_models_zfc_l hZFC hU)
local_alias "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_models_zfc_l hZFC hU)))

/-- 副本的全前驱方程，特别允许源对象为 Vκ 的任意子集。 -/
noncomputable def Nu_copy_d (A : M.Domain) (q : (N).Domain) : Prop := ∀ v,
  (N).mem v q ↔ ∃ x, M.mem x A ∧ Nu_image_d I hU.1 x v

theorem Nu_copy_d.unique_l {A : M.Domain} {q r : (N).Domain}
    (h : Nu_copy_d hZFC hU A q) (k : Nu_copy_d hZFC hU A r) : q = r :=
  (nu_extensional_l hZFC hU).eq_of_same_members q r (fun v => (h v).trans (k v).symm)

theorem Nu_copy_d.source_unique_l {A B : M.Domain} {q : (N).Domain}
    (h : Nu_copy_d hZFC hU A q) (k : Nu_copy_d hZFC hU B q) : A = B := by
  apply Z.1.eq_of_same_members A B
  intro x
  obtain_dep ⟨v, image⟩ := nu_image_total_l I hU.1 Z x
  have read {C : M.Domain} (copy : Nu_copy_d hZFC hU C q) : (N).mem v q ↔ M.mem x C := by
    constructor
    · intro hv
      obtain_dep ⟨y, hy, jy⟩ := (copy v).mp hv
      exact (nu_image_eq_l I hU.1 hU.2.1 jy image).mp rfl ▸ hy
    · exact fun hx => (copy v).mpr ⟨x, hx, image⟩
  exact (read h).symm.trans (read k)

theorem Nu_copy_d.subset_l {A B : M.Domain} {q r : (N).Domain}
    (h : Nu_copy_d hZFC hU A q) (k : Nu_copy_d hZFC hU B r) :
    (N).MemberSubset q r ↔ M.MemberSubset A B := by
  constructor
  · intro sub x hx
    obtain_dep ⟨v, image⟩ := nu_image_total_l I hU.1 Z x
    obtain_dep ⟨y, hy, image'⟩ := (k v).mp (sub v ((h v).mpr ⟨x, hx, image⟩))
    exact (nu_image_eq_l I hU.1 hU.2.1 image' image).mp rfl ▸ hy
  · intro sub v hv
    obtain_dep ⟨x, hx, image⟩ := (h v).mp hv
    exact (k v).mpr ⟨x, sub x hx, image⟩

/-- 每个实际代表都有真实的地面子集迹；只用分离与常值原子比较。 -/
theorem nu_trace_l (X : M.Domain) (q : (N).Domain) : ∃ A, M.MemberSubset A X ∧
    ∀ x v, M.mem x X → Nu_image_d I hU.1 x v → ((N).mem v q ↔ M.mem x A) := by
  refine Quotient.inductionOn q (fun f => ?_)
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.forallMem .newest
      (.existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 4)) (.mem (.bound 3) .newest)))) }
  let ρ : Env M 2 := ⟨Fin.cases f.graph (fun _ => U), fun _ => X⟩
  obtain_dep ⟨A, sep⟩ := ZF.separation_exists_d Z φ ρ X
  have read x : M.mem x A ↔ M.mem x X ∧ ∃ E, M.mem E U ∧ ∀ ξ, M.mem ξ E →
      ∃ y, Rd_entry_d ξ y f.graph ∧ M.mem x y := by
    simpa only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_mem_iff] using! sep x
  refine ⟨A, fun x hx => ((read x).mp hx).1, fun x v hx image => ?_⟩
  obtain ⟨c, hc, rfl⟩ := image
  change Nu_mem_d I U c f ↔ M.mem x A
  constructor
  · rintro ⟨E, hE, point⟩
    refine (read x).mpr ⟨hx, E, hE, fun ξ hξ => ?_⟩
    obtain_dep ⟨z, y, hz, hy, hzy⟩ := point ξ hξ
    exact ⟨y, hy, c.function.2 ξ z x hz (hc ξ (hU.1.1 E hE ξ hξ)) ▸ hzy⟩
  · intro h
    obtain_dep ⟨_, E, hE, point⟩ := (read x).mp h
    exact ⟨E, hE, fun ξ hξ => (point ξ hξ).elim fun y hy =>
      ⟨x, y, hc ξ (hU.1.1 E hE ξ hξ), hy.1, hy.2⟩⟩

variable {ω V : M.Domain} (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
  (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ V)
include hω hωκ hκ hn complete normal rank

/-- 所有 A⊆Vκ 均有真实副本；所需注入来自原测度推出的不可达枚举。 -/
theorem nu_rank_subset_copy_l {A : M.Domain} (sub : M.MemberSubset A V) :
    ∃ q : (N).Domain, Nu_copy_d hZFC hU A q := by
  have measurable : Measurable_d I κ :=
    ⟨ed_cardinal_l I Z hκ hU hn complete, ω, U, hω, hωκ, hU, hn, complete⟩
  obtain_dep ⟨b, hb⟩ := ZFC.inaccessible_enumeration_l I hZFC hω hωκ
    (measurable.regular_l I Z) (measurable.strong_limit_l I hZFC) rank
  obtain_dep ⟨e, he⟩ := ZF.exists_inverseBijection Z I hb
  exact nu_seed_exists_l Z hκ hU hn complete normal he.1 sub

/-- Vκ 的种子已经传递，因为每个低秩常值像均无额外前驱。 -/
theorem nu_rank_transitive_copy_l : ∃ B : (N).Domain,
    Nu_copy_d hZFC hU V B ∧ (N).TransitiveSet B := by
  obtain_dep ⟨B, copy⟩ := nu_rank_subset_copy_l hZFC hU hω hωκ hκ hn complete normal rank (fun _ h => h)
  refine ⟨B, copy, fun q hq r hr => ?_⟩
  obtain_dep ⟨x, hx, image⟩ := (copy q).mp hq
  obtain_dep ⟨y, hy, jy⟩ := (nu_rank_pred_l Z hZFC hω hωκ hκ hU hn complete rank hx image r).mp hr
  exact (copy r).mpr ⟨y, v_transitive_l I rank x hx y hy, jy⟩

/-- 真实双向幂集覆盖，并非仅地面子集向超幂的单向包含。 -/
theorem nu_rank_power_l : ∃ P B Q, M.IsPowerSetOf P V ∧ Nu_copy_d hZFC hU V B ∧
    (N).TransitiveSet B ∧ (N).IsPowerSetOf Q B ∧
    (∀ A, M.mem A P → ∃ q, (N).mem q Q ∧ Nu_copy_d hZFC hU A q) ∧
    (∀ q, (N).mem q Q → ∃ A, M.mem A P ∧ Nu_copy_d hZFC hU A q) ∧
    (∀ A q, M.mem A P → Nu_copy_d hZFC hU A q → (N).mem q Q) := by
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet Z V
  obtain_dep ⟨B, copy, trans⟩ := nu_rank_transitive_copy_l hZFC hU hω hωκ hκ hn complete normal rank
  obtain_dep ⟨Q, target⟩ := ZF.exists_powerSet NZ B
  have bound {A : M.Domain} {q : (N).Domain} (sub : M.MemberSubset A V)
      (hc : Nu_copy_d hZFC hU A q) : (N).mem q Q := (target q).mpr (fun v hv => by
    obtain_dep ⟨x, hx, image⟩ := (hc v).mp hv
    exact (copy v).mpr ⟨x, sub x hx, image⟩)
  refine_pack ⟨P, B, Q, power, copy, trans, target, ?_, ?_, fun A q hA hc => bound ((power A).mp hA) hc⟩
  · intro A hA
    obtain_dep ⟨q, hc⟩ := nu_rank_subset_copy_l hZFC hU hω hωκ hκ hn complete normal rank ((power A).mp hA)
    exact ⟨q, bound ((power A).mp hA) hc, hc⟩
  · intro q hq
    obtain_dep ⟨A, sub, read⟩ := nu_trace_l hZFC hU V q
    refine ⟨A, (power A).mpr sub, fun v => ?_⟩
    constructor
    · intro hv
      obtain_dep ⟨x, hx, image⟩ := (copy v).mp (((target q).mp hq) v hv)
      exact ⟨x, (read x v hx image).mp hv, image⟩
    · rintro ⟨x, hx, image⟩
      exact (read x v (sub x hx) image).mpr hx

omit normal in
/-- 低秩集合的副本等于其常值像；这是两层成员比较的关键识别。 -/
theorem nu_rank_copy_image_l {x : M.Domain} (hx : M.mem x V) {q : (N).Domain}
    (copy : Nu_copy_d hZFC hU x q) : Nu_image_d I hU.1 x q := by
  obtain_dep ⟨p, image⟩ := nu_image_total_l I hU.1 Z x
  have hc : Nu_copy_d hZFC hU x p := nu_rank_pred_l Z hZFC hω hωκ hκ hU hn complete rank hx image
  exact hc.unique_l hZFC hU copy ▸ image

omit normal in
/-- 两个任意低秩子集的成员关系也精确保持，而不只保持各自的前驱枚举。 -/
theorem nu_rank_copy_member_l {A C : M.Domain} (sub : M.MemberSubset C V)
    {q r : (N).Domain} (qa : Nu_copy_d hZFC hU A q) (rc : Nu_copy_d hZFC hU C r) :
    (N).mem q r ↔ M.mem A C := by
  constructor
  · intro h
    obtain_dep ⟨x, hx, image⟩ := (rc q).mp h
    have xc : Nu_copy_d hZFC hU x q := nu_rank_pred_l Z hZFC hω hωκ hκ hU hn complete rank (sub x hx) image
    exact (qa.source_unique_l hZFC hU xc).symm ▸ hx
  · intro h
    exact (rc q).mpr ⟨A, h, nu_rank_copy_image_l hZFC hU hω hωκ hκ hn complete rank (sub A h) qa⟩

end YesMetaZFC.SetTheory.LargeCardinal
