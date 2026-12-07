import YesMetaZFC.SetTheory.InnerModel.Jensen.Constructibility
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Separation

section _merged_0_Collection
/-! # ZF 背景下 J 的全收集

将任意公式相对化到 J，收集背景见证后取其 J 部分，最后用统一的 J 层包住它们。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem jl_trace_l (hZF : M.Models ZF) (B : M.Domain) :
    ∃ D, ∀ x, M.mem x D ↔ M.mem x B ∧ L_d x := by
  let φ : UnarySchema 0 := { code := closedₛ l_m .newest }
  obtain ⟨D, hd⟩ := ZF.separation_exists_d hZF φ (jh_env_l B) B
  exact ⟨D, fun x => (hd x).trans (and_congr_right fun _ => readₛ l_sat_l (ZF.modelsKP hZF) _ _)⟩

theorem l_model_full_collection_l (hZF : M.Models ZF) {n} (φ : BinarySchema n)
    (ρ : Env (l_model_l (ZF.models_kpi_l hZF)) n)
    (X : (l_model_l (ZF.models_kpi_l hZF)).Domain)
    (ht : ∀ x, (l_model_l (ZF.models_kpi_l hZF)).mem x X → ∃ y, φ.denote ρ x y) :
    ∃ Y : (l_model_l (ZF.models_kpi_l hZF)).Domain,
      ∀ x, (l_model_l (ZF.models_kpi_l hZF)).mem x X →
        ∃ y, (l_model_l (ZF.models_kpi_l hZF)).mem y Y ∧ φ.denote ρ x y := by
  let hM := ZF.models_kpi_l hZF
  let N := l_model_l hM
  let η := image_env_l (M := N) (N := M) Subtype.val ρ
  let ψ : BinarySchema n := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, φ.code.closed]] .conj (l_m .newest) (l_rel_m φ.code.erase) }
  have hψ x y : ψ.denote η x y ↔ L_d y ∧ Formula.satisfies ((η.push x).push y) (l_rel_m φ.code.erase) := by
    simp only [ψ, schema_eval, Formula.satisfies_conj_iff, l_sat_l (ZF.modelsKP hZF),
      Definitional.Term.eval_newest]
  have tr (x y : N.Domain) : φ.denote ρ x y ↔
      Formula.satisfies ((η.push x.val).push y.val) (l_rel_m φ.code.erase) := by
    have h := l_rel_sat_l hM φ.code.erase ((ρ.push x).push y)
    rw [image_env_push_l (M := N) (N := M) Subtype.val (ρ.push x) y,
      image_env_push_l (M := N) (N := M) Subtype.val ρ x] at h
    exact (BinarySchema.denote_iff φ ρ x y).trans h
  obtain ⟨B, hB⟩ := ZF.collection_exists_d hZF ψ η X.val (by
    intro x hx
    let z : N.Domain := ⟨x, l_transitive_l hM X.property hx⟩
    obtain ⟨y, hy⟩ := ht z hx
    exact ⟨y.val, (hψ x y.val).mpr ⟨y.property, (tr z y).mp hy⟩⟩)
  obtain ⟨D, hD⟩ := jl_trace_l hZF B
  obtain_dep ⟨a, Y, ha, hy⟩ := l_bound_l hM (fun x hx => ((hD x).mp hx).2)
  refine ⟨⟨Y, l_layer_l hM ha⟩, fun x hx => ?_⟩
  obtain_dep ⟨y, hyB, hp⟩ := hB x.val hx
  have hp := (hψ x.val y).mp hp
  exact ⟨⟨y, hp.1⟩, hy y ((hD y).mpr ⟨hyB, hp.1⟩), (tr x ⟨y, hp.1⟩).mpr hp.2⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Collection

section _merged_1_PowerSet
/-! # J 内部的幂集

背景幂集的 J 部分先取得层界，再在 J 内以有界子集公式分离。
得到的成员规格遍历 J 的对象域，准确表达 J 自身的全部子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem l_model_power_l (hZF : M.Models ZF)
    (X : (l_model_l (ZF.models_kpi_l hZF)).Domain) :
    ∃ P : (l_model_l (ZF.models_kpi_l hZF)).Domain,
      (l_model_l (ZF.models_kpi_l hZF)).IsPowerSetOf P X := by
  let hM := ZF.models_kpi_l hZF
  let N := l_model_l hM
  have sub (x : N.Domain) : N.MemberSubset x X ↔ M.MemberSubset x.val X.val :=
    ⟨fun h y hy => h ⟨y, l_transitive_l hM x.property hy⟩ hy, fun h y hy => h y.val hy⟩
  obtain ⟨P, hp⟩ := ZF.exists_powerSet hZF X.val
  obtain ⟨D, hd⟩ := jl_trace_l hZF P
  obtain_dep ⟨a, U, ha, hu⟩ := l_bound_l hM (fun x hx => ((hd x).mp hx).2)
  let W : N.Domain := ⟨U, l_layer_l hM ha⟩
  let φ : Delta0UnarySchema 1 := { code := closedₛ Formula.subset .newest (.bound 1), delta0 := deltaₛ .atom _ _ _ }
  let ρ := rd_seed_env_l (M := N) X
  obtain ⟨Q, hq⟩ := l_model_separation_l hM φ ρ W
  have hq' (x : N.Domain) : N.mem x Q ↔ N.mem x W ∧ N.MemberSubset x X :=
    (hq x).trans (and_congr_right fun _ => readₛ Formula.satisfies_subset_iff _ _ _)
  exact ⟨Q, fun x => (hq' x).trans ⟨And.right,
    fun hx => ⟨hu x.val ((hd x.val).mpr ⟨(hp x.val).mpr ((sub x).mp hx), x.property⟩), hx⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_PowerSet

section _merged_2_Model
/-! # 任意 ZF 模型中的 Jensen 内模型

沿用同一个 J 隶属结构。新增的全分离、全收集和内部幂集逐项满足原 ZF 公理，
再接上已经完成的内部层级识别，得到 ZF + V=L 的实际模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem l_model_zf_l (hZF : M.Models ZF) : (l_model_l (ZF.models_kpi_l hZF)).Models ZF := by
  have hKP := l_model_kp_l (ZF.models_kpi_l hZF)
  refine ⟨hKP.1, fun s hs => ?_⟩
  cases hs with
  | extensionality => exact hKP.2 _ .extensionality
  | emptySet => exact hKP.2 _ .emptySet
  | pairing => exact hKP.2 _ .pairing
  | union => exact hKP.2 _ .union
  | infinity => exact hKP.2 _ .infinity
  | foundation => exact hKP.2 _ .foundation
  | powerSet =>
    rw [Structure.satisfiesSentence_iff]
    exact fun f => (Axioms.satisfies_powerSet_iff f).mpr (l_model_power_l hZF)
  | separation φ =>
    rw [Structure.satisfiesSentence_iff]
    intro f
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ)).mpr
    intro b
    exact (Axioms.Schema.separation_sat_iff_d ⟨b, f⟩ φ).mpr (l_model_full_separation_l hZF φ ⟨b, f⟩)
  | collection φ =>
    rw [Structure.satisfiesSentence_iff]
    intro f
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ)).mpr
    intro b
    exact (Axioms.Schema.collection_sat_iff_d ⟨b, f⟩ φ).mpr (l_model_full_collection_l hZF φ ⟨b, f⟩)

/-- 模型允许外部非标准、非良基；序数、量词和构造历史仍由各自模型内部解释。 -/
theorem l_model_zfl_l (hZF : M.Models ZF) : (l_model_l (ZF.models_kpi_l hZF)).Models ZFL := by
  refine ⟨(l_model_zf_l hZF).1, fun s hs => ?_⟩
  cases hs with
  | zf hs => exact (l_model_zf_l hZF).2 s hs
  | constructible => exact l_model_vl_l (ZF.models_kpi_l hZF)

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Model
