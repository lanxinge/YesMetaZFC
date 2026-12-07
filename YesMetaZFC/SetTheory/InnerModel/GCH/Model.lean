import YesMetaZFC.SetTheory.InnerModel.Condensation.Size
import YesMetaZFC.SetTheory.Collapse.Sigma1Bound
import YesMetaZFC.SetTheory.InnerModel.Jensen.Separation
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Choice
import YesMetaZFC.SetTheory.GeneralizedContinuum

section _merged_0_Bounds
/-! # GCH 的两个 Jensen 层界

唯一 Σ₁ 层值经小壳坍塌保持基数界；κ 子集则由 J 凝聚进入高度小于 κ⁺ 的层。
所有大小比较都由模型内部的集合编码单射见证。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- |a|≤κ 且 κ 无限时，|Jₐ|≤κ；层值使用真实的 Σ₁ 递归图。 -/
theorem jh_cardinal_bound_l (hZFC : M.Models ZFC) {ω κ a U : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ)
    (ha : M.IsOrdinal a) (hc : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) a κ)
    (hU : Jh_value_d a U) : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) U κ :=
  s1_value_bound_l hZFC hω hκ ha.transitive hc (rc_value_s jh_op_s) (jh_env_l a) hU
    (fun _ h => jh_value_unique_l (ZF.models_kpi_l (ZFC.models_zf_l hZFC)) hU h)

/-- 每个构造性的 κ 子集属于 J_{κ⁺}；κ⁺ 是背景模型的实际 Hartogs 数。 -/
theorem jh_subset_bound_l (hZFC : M.Models ZFC) {ω κ θ V x : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ)
    (hθ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ κ)
    (hV : Jh_value_d θ V) (hx : L_d x) (hxκ : M.MemberSubset x κ) : M.mem x V := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let hM := ZF.models_kpi_l hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨a, U, ha, hU⟩ := l_finite_bound_l hM (n := 2) (Fin.cases κ (fun _ => x))
    (Fin.cases (l_ordinal_l hM hκ.1.1) (fun _ => hx))
  obtain ⟨A, hA⟩ := KP.exists_insert hKP κ x
  have hAU : M.MemberSubset A U := fun z hz => ((hA z).mp hz).elim
    (jh_value_transitive_l hM ha.2 κ (hU 0) z) (fun he => he ▸ hU 1)
  obtain ⟨G, hG⟩ := ZF.exists_identityBijection hZF I κ
  have hc := ZF.infinite_insert_l I hZF hω hκ ⟨G, hG.1⟩ hA
  obtain_dep ⟨X, hs, hAX, hXκ⟩ := Internal.s1_hull_l I hZFC hω hκ ⟨x, hU 1⟩ hAU hc
  obtain_dep ⟨b, B, F, hb, hf, hbx, fixed⟩ := jc_bounded_condensation_l hM ha.1 ha.2 hs
  obtain ⟨H, hH⟩ := hbx
  obtain ⟨K, hK⟩ := hXκ
  have hbθ := (hθ.2 b hb.1).mpr (ZF.exists_compositionInjection hZF I hH hK)
  have hxx := fixed κ hκ.1.1.transitive (fun z hz => hAX z ((hA z).mpr (Or.inl hz)))
    x (hAX x ((hA x).mpr (Or.inr rfl))) hxκ
  exact jh_value_transitive_l hM hV B (jh_value_mem_l hM hbθ hb.2 hV) x (hf.function.bound_l hxx).2

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Bounds

section _merged_1_Model
/-! # 任意 ZF 模型中的 Jensen 内模型满足 GCH

在 ZF+V=L 内由 Jensen 序导出选择；凝聚给出 P(κ)⊆J_{κ⁺}，Σ₁ 层值的
基数界给出 |J_{κ⁺}|≤κ⁺。Cantor 与内部序型定理将此上界提升为实际双射。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem js_power_bound_l (hZF : M.Models ZF) (hVL : M.SatisfiesSentence Axioms.vl_axiom)
    {ω κ P θ : M.Domain} (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP hZF)) ω κ)
    (hP : M.IsPowerSetOf P κ) (hθ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP hZF)) θ κ) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP hZF)) P θ := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let hZFC := js_zfc_l hZF hVL
  let hM := ZF.models_kpi_l hZF
  have all : ∀ x : M.Domain, L_d x := (vl_sat_l (ZF.modelsKP hZF) (fun _ => κ)).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp hVL (fun _ => κ))
  obtain ⟨U, hU⟩ := jh_value_exists_l hM θ
  have hPU : M.MemberSubset P U := fun x hx => jh_subset_bound_l hZFC hω hκ hθ hU (all x) ((hP x).mp hx)
  obtain ⟨F, hF⟩ := ZF.exists_identityBijection hZF I κ
  have hkθ := (hθ.2 κ hκ.1.1).mpr ⟨F, hF.1⟩
  obtain ⟨G, hG⟩ := ZF.exists_inclusionInjection hZF I (hθ.1.transitive κ hkθ)
  obtain ⟨H, hH⟩ := hκ.2
  have hθi : M.IsInfiniteCardinal I ω θ := ⟨hθ.isCardinal hZF I, ZF.exists_compositionInjection hZF I hH hG⟩
  obtain ⟨J, hJ⟩ := ZF.exists_identityBijection hZF I θ
  obtain ⟨K, hK⟩ := jh_cardinal_bound_l hZFC hω hθi hθ.1 ⟨J, hJ.1⟩ hU
  obtain ⟨L, hL⟩ := ZF.exists_inclusionInjection hZF I hPU
  exact ZF.exists_compositionInjection hZF I hL hK

/-- ZF+V=L 中每个无限基数的幂集都与其后继基数实际等势。 -/
theorem js_gch_l (hZF : M.Models ZF) (hVL : M.SatisfiesSentence Axioms.vl_axiom) :
    GCH_d (kp_pair_l (ZF.modelsKP hZF)) := fun _ _ _ _ hω hκ hP hθ =>
  ZF.hartogs_power_eq_l (kp_pair_l (ZF.modelsKP hZF)) hZF hP hθ (js_power_bound_l hZF hVL hω hκ hP hθ)

theorem js_gch_sentence_l (hZF : M.Models ZF) (hVL : M.SatisfiesSentence Axioms.vl_axiom) :
    M.SatisfiesSentence (gch_sentence_l kpair_convention_l) := by
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (gch_sat_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1 ⟨Fin.elim0, f⟩).mpr (js_gch_l hZF hVL)

/-- 外部只需 ZF；幂集、后继基数、双射与全部量词均在同一个实际 L 模型内解释。 -/
theorem l_model_gch_l (hZF : M.Models ZF) :
    (l_model_l (ZF.models_kpi_l hZF)).Models (ZFC_GCH kpair_convention_l) := by
  refine ⟨(l_model_zf_l hZF).1, fun s hs => ?_⟩
  rcases hs with hs | rfl
  · exact (l_model_zfc_l hZF).2 s hs
  · exact js_gch_sentence_l (l_model_zf_l hZF) (l_model_vl_l (ZF.models_kpi_l hZF))

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Model
