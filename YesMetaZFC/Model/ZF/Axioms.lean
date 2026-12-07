import YesMetaZFC.Model.ZF.Collection
import YesMetaZFC.SetTheory.Axioms.ZF

/-! # 秩初段的全部 ZF 公理

子集的秩至多为原集合的秩。配对及幂集只需再上升一个后继层，
因此分离、并集与幂集的通常树构造都留在同一个量词域中。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo Logic Logic.FirstOrder SetTheory SetTheory.Definitional
universe u
attribute [local implicit_reducible] SetTheory.signature

theorem rk_subset_le (em : EM) {a b : V.{u}} (h : V.sub a b) : a ≼ b :=
  rk_le_iff.mpr fun i => rk_mem em (h _ (V.elem_mem a i))

theorem rk_domain_pair (em : EM) {a b : V.{u}} (ha : rk_domain a) (hb : rk_domain b) :
    rk_domain (V.pair a b) := by
  have cover (t : V.{u}) (h : a ≼ t) (k : b ≼ t) : V.pair a b ≼ V.succ t := by
    apply rk_le_iff.mpr
    rintro ⟨j⟩
    cases j <;> first | exact ⟨.inr ⟨⟩, h⟩ | exact ⟨.inr ⟨⟩, k⟩
  rcases em (a ≼ b) with h | h
  · exact fun r hr => rk_domain_succ em hb r (rk_trans hr (cover b h (rk_refl _)))
  · exact fun r hr => rk_domain_succ em ha r (rk_trans hr (cover a (rk_refl _) (rk_weaken (rk_not_le em h))))

theorem rk_domain_union {a : V.{u}} (ha : rk_domain a) : rk_domain (V.union a) := by
  have le : V.union a ≼ a := rk_le_iff.mpr fun ⟨i, j⟩ => ⟨i, rk_child_le _ j⟩
  exact fun r hr => ha r (rk_trans hr le)

theorem rk_domain_power (em : EM) {a : V.{u}} (ha : rk_domain a) : rk_domain (V.power a) := by
  have le : V.power a ≼ V.succ a := rk_le_iff.mpr fun i =>
    ⟨.inr ⟨⟩, rk_subset_le em ((V.power_mem a _).mp (V.elem_mem _ i))⟩
  exact fun r hr => rk_domain_succ em ha r (rk_trans hr le)

private theorem rk_separation (em : EM) {n} (φ : Project.UnarySchema n) :
    rk_model.{u}.holds (Project.fo_sentence (Axioms.Schema.separation φ)) := by
  intro ρ _
  apply rk_close (Axioms.Schema.separationCore φ) (Axioms.Schema.separation_core_closed φ) ρ
  intro τ _ a ha
  let ψ := Project.fo_formula φ.code.erase φ.code.closed
  let P (x : V.{u}) := rk_sat rk_domain ψ (τ.pushBound x)
  letI (x : V.{u}) : St (P x) := ⟨em_dn em⟩
  let b := V.sep a P
  have mem (x : V.{u}) : x ∈ b ↔ x ∈ a ∧ P x :=
    V.sep_mem a x P fun e => (rk_sat_congr (fun _ => Iff.rfl) ψ (env_push (env_refl τ) e)).mp
  have le : b ≼ a := rk_subset_le em (fun x hx => ((mem x).mp hx).1)
  refine ⟨b, fun r hr => ha r (rk_trans hr le), fun x _ => ?_⟩
  have read := rk_formula_bind rk_domain φ.code.erase φ.code.closed (.bound ∘ BoundEmbedding.unaryUnderTwo)
    (fun _ => rfl) (((τ.pushBound a).pushBound b).pushBound x) (τ.pushBound x)
    (fun i => fin_cases rfl (fun _ => rfl) i)
  exact (mem x).trans (and_congr Iff.rfl read.symm)

/-- 小树的双模拟解释满足全部原 ZF 公理，含两条任意有限参数模式。 -/
theorem rk_models_zf_of_em (em : EM) : rk_model.{u}.models (Project.fo_theory SetTheory.ZF) := by
  rintro _ ⟨s, hs, rfl⟩
  cases hs with
  | separation φ => exact rk_separation em φ
  | collection φ => exact rk_collection_of_em em φ
  | extensionality =>
    intro _ _ a ha b hb h
    exact V.ext fun x => ⟨fun hx => (h x (rk_domain_mem em ha hx)).mp hx,
      fun hx => (h x (rk_domain_mem em hb hx)).mpr hx⟩
  | emptySet => exact fun _ _ => ⟨V.empty, rk_domain_empty, fun x _ => V.empty_mem x⟩
  | pairing => exact fun _ _ a ha b hb => ⟨V.pair a b, rk_domain_pair em ha hb, fun x _ =>
      (V.pair_mem a b x).trans ⟨em_dn em, nn_in⟩⟩
  | union =>
    intro _ _ a ha
    refine ⟨V.union a, rk_domain_union ha, fun x _ => ?_⟩
    exact (V.union_mem a x).trans ⟨fun h => (em_dn em h).elim fun y ⟨hy, hx⟩ =>
      ⟨y, rk_domain_mem em ha hy, hy, hx⟩, fun ⟨y, _, hy, hx⟩ => nn_in ⟨y, hy, hx⟩⟩
  | powerSet =>
    intro _ _ a ha
    exact ⟨V.power a, rk_domain_power em ha, fun x hx => (V.power_mem a x).trans
      ⟨fun h y _ hy => h y hy, fun h y hy => h y (rk_domain_mem em hx hy) hy⟩⟩
  | infinity =>
    intro _ _
    refine ⟨V.omega, rk_domain_omega em, ⟨V.empty, rk_domain_empty, fun x _ => V.empty_mem x, V.omega_zero⟩,?_⟩
    exact fun a ha h => ⟨V.succ a, rk_domain_succ em ha, fun x _ =>
      (V.succ_mem a x).trans ⟨em_dn em, nn_in⟩, V.omega_succ h⟩
  | foundation =>
    rintro _ _ a ha ⟨x, _, hx⟩
    obtain_dep ⟨m, hm, hmin⟩ := em_dn em (V.foundation a (nn_in ⟨x, hx⟩))
    exact ⟨m, rk_domain_mem em ha hm, hm, fun y _ => hmin y⟩

theorem rk_models_zf : rk_model.{u}.models (Project.fo_theory SetTheory.ZF) :=
  rk_models_zf_of_em Classical.em

end YesMetaZFC.Model.RankModel
