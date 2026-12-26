import YesMetaZFC.SetTheory.InnerModel.Relative.LarSeed
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
open scoped YesMetaZFC.Tactic.Slim

/-! # 闭断言到 L(A, ℝ) 的原公式相对化 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

theoremₛ la_assert_sat_l (S : M.Domain) (hS : M.TransitiveSet S) {φ : Formula 1 0} (hc : φ.FreeClosed)
    {d} (ρ : Env M d) (T : Term d) (hT : T.eval ρ = S) :
    Formula.satisfies ρ (la_rel_m φ T Fin.elim0) ↔
      (la_model_l S (ZF.models_kpi_l hZF)).SatisfiesSentence (Sentence.ofFormula φ hc) := by
  let N := la_model_l S (ZF.models_kpi_l hZF)
  let η : Env N 0 := ⟨Fin.elim0,fun _ => ⟨S,la_seed_l S (ZF.models_kpi_l hZF)⟩⟩
  rw [Structure.satisfiesSentence_iff]
  refine (la_rel_sat_l (ZF.models_kpi_l hZF) S hS φ hc η ρ T Fin.elim0 hT (fun i => Fin.elim0 i)).trans ?_
  exact ⟨fun h f => (Formula.closed_env_l φ hc (ρ := η) (η := ⟨Fin.elim0,f⟩) rfl).mp h,fun h => h η.free⟩

noncomputable def lar_assert_m (φ : Formula 1 0) : Formula 1 1 := .existsE (.existsE (.existsE
  (.conj (baire_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1))
    (.conj (lar_tc_m (.bound 3) (.bound 1) .newest) (la_rel_m φ .newest Fin.elim0)))))

theoremₛ lar_assert_closed_l {φ : Formula 1 0} (hc : φ.FreeClosed) : (lar_assert_m φ).FreeClosed := by
  simp only [lar_assert_m,Definitional.Formula.FreeClosed]
  exact ⟨baire_free_l _ _ rfl rfl,lar_tc_m_freeClosed _ _ _ rfl rfl rfl,
    la_rel_closed_l _ hc _ _ rfl (fun i => Fin.elim0 i)⟩

theoremₛ lar_assert_sat_l {φ : Formula 1 0} (hc : φ.FreeClosed) (ρ : Env M 1) :
    Formula.satisfies ρ (lar_assert_m φ) ↔
      (lar_model_l hZF (ρ.bound 0)).SatisfiesSentence (Sentence.ofFormula φ hc) := by
  simp only [lar_assert_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    baire_sat_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1,lar_tc_sat_l]
  constructor
  · rintro ⟨ω,B,S,space,tc,truth⟩
    have seed : Lar_seed_d hZF ω (ρ.bound 0) B S := ⟨space,tc⟩
    rw [lar_model_eq_l hZF seed]
    exact (la_assert_sat_l hZF S seed.2.1 hc (((ρ.push ω).push B).push S) .newest rfl).mp truth
  · intro h
    obtain ⟨ω,B,S,seed⟩ := lar_seed_exists_l hZF (ρ.bound 0)
    rw [lar_model_eq_l hZF seed] at h
    exact ⟨ω,B,S,seed.1,seed.2,(la_assert_sat_l hZF S seed.2.1 hc (((ρ.push ω).push B).push S) .newest rfl).mpr h⟩

/-- 无外加谓词时，以实数域的传递闭包为种子。 -/
noncomputable def lr_assert_m (φ : Formula 1 0) : Formula 1 0 := .existsE (.existsE (.existsE
  (.conj (baire_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1))
    (.conj (tc_m (.bound 1) .newest)
      (la_rel_m φ .newest Fin.elim0)))))

theoremₛ lr_assert_closed_l {φ : Formula 1 0} (hc : φ.FreeClosed) : (lr_assert_m φ).FreeClosed := by
  simp only [lr_assert_m, Definitional.Formula.FreeClosed]
  exact ⟨baire_free_l _ _ rfl rfl, tc_m_freeClosed _ _ rfl rfl,
    la_rel_closed_l _ hc _ _ rfl (fun i => Fin.elim0 i)⟩

theoremₛ lr_assert_sat_l {φ : Formula 1 0} (hc : φ.FreeClosed) (ρ : Env M 0) : Formula.satisfies ρ (lr_assert_m φ) ↔
    (InnerModel.Relative.lr_model_l hZF).SatisfiesSentence (Sentence.ofFormula φ hc) := by
  simp only [lr_assert_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    baire_sat_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1, tc_sat_l]
  constructor
  · rintro ⟨ω, B, S, hB, hS, ht⟩
    have h : Lr_seed_d hZF ω B S := ⟨hB, hS⟩
    rw [lr_model_eq_l hZF h]
    exact (la_assert_sat_l hZF S hS.1 hc (((ρ.push ω).push B).push S) .newest rfl).mp ht
  · intro ht
    haveₛ⟨ω, B, S, h⟩ := lr_seed_exists_l hZF
    rw [lr_model_eq_l hZF h] at ht
    exact_pack ⟨ω, B, S, h.1, h.2, (la_assert_sat_l hZF S h.2.1 hc (((ρ.push ω).push B).push S) .newest rfl).mpr ht⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
