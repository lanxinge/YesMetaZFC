import YesMetaZFC.Model.Henkin.TruthLemma
import YesMetaZFC.Model.Henkin.Schedule
import YesMetaZFC.Model.Henkin.Conservativity
import YesMetaZFC.Tactic.ObtainDep

/-!
# 内在 Henkin 签名上的强完备性

本模块先收束已经处于 `HSignature σ` 中、且背景公理不含见证常量的理论。典范模型
直接解释该内在签名，不再携带 admissibility、句子闭合证书或任意变量环境。

任意原签名理论到本终点的保守提升属于独立的签名迁移层，不在这里恢复旧兼容接口。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace Completeness
namespace Henkin

open HenkinSignature

universe u v w x

namespace CanonicalModel

/-- 任意 Henkin 完成结果的典范模型都满足背景理论。 -/
theorem models_background {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)} {background : Background T}
    (result : Result background) :
    Theory.Models (model result) T := by
  intro sentence hSentence
  have hCandidate := result.contains_background hSentence
  simpa [Formula.TrueIn, canonical_env] using
    (truth_lemma result sentence).mpr hCandidate

/-- x=t 的存在见证表明，每个闭项商类都是某个按自然数编号的见证常量。 -/
theorem witness_surjective_m {σ : Signature.{u,v,w}} [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)} {background : Background T} (result : Result background) (s : σ.SortSymbol) :
    Function.Surjective (fun i => classOf result (witnessTerm (σ := σ) s i)) := by
  intro a
  obtain ⟨t, ht⟩ := Quotient.exists_rep a
  let φ : Formula (HSignature σ) [s] [] := .equal (.bvar .here) (t.weakenBound (σ := HSignature σ) s)
  have inst (z : OpenTerm (HSignature σ) [] s) : φ.instantiateTop z = .equal z t := by
    simp only [φ, Formula.instantiateTop_equal, Term.instantiateTop_bvar_here, Term.instantiateTop_weakenBound]
  have ex := result.exists_mem_iff.mpr (show ∃ z, result.candidate (φ.instantiateTop z) from
    ⟨t, (inst t) ▸ result.equal_mem_refl t⟩)
  obtain ⟨i, hi⟩ := result.witnessed s φ ex
  rw [inst] at hi
  exact ⟨i, (Quotient.sound (show Equivalent result _ _ from hi)).trans ht⟩

end CanonicalModel

namespace Construction

noncomputable section

/-- 从空候选开始完成背景理论。 -/
noncomputable def background_result {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ) :
    Result background :=
  result (Stage.initial background) schedule

/-- 从目标否定开始完成背景理论。 -/
noncomputable def refutation_result {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ)
    (sentence : Sentence (HSignature σ))
    (hNotDerives : ¬ Derives T [] sentence) :
    Result background :=
  result (Stage.refutation_seed background sentence hNotDerives) schedule

/-- 反例完成结果保留种子中的目标否定。 -/
theorem refutation_result_contains_neg {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ)
    (sentence : Sentence (HSignature σ))
    (hNotDerives : ¬ Derives T [] sentence) :
    (refutation_result background schedule sentence hNotDerives).candidate
      (.neg sentence) := by
  change
    candidate (Stage.refutation_seed background sentence hNotDerives)
      schedule (.neg sentence)
  exact candidate_of_initial (by
    simp [Stage.refutation_seed, Stage.seed])

end

end Construction

/-- 同一个 Henkin 完成结果同时给出模型与各排序的见证常量枚举。 -/
theorem enumerated_background_m {σ : Signature.{u,v,w}} [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)} (background : Background T) (schedule : Schedule σ) :
    ∃ M : Structure.{u, max u v, w, max v w} (HSignature σ), Theory.Models M T ∧
      ∃ E : ∀ s, Nat → M.Carrier s, ∀ s, Function.Surjective (E s) := by
  let result := Construction.background_result background schedule
  exact ⟨CanonicalModel.model result, CanonicalModel.models_background result,
    fun s i => CanonicalModel.classOf result (witnessTerm (σ := σ) s i), CanonicalModel.witness_surjective_m result⟩

/-- 一致的无见证背景理论在公平调度下具有典范模型。 -/
theorem exists_model_of_background {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ) :
    ∃ M : Structure.{u, max u v, w, max v w} (HSignature σ),
      Theory.Models M T := by
  obtain_dep ⟨M, hm, _⟩ := enumerated_background_m background schedule
  exact ⟨M, hm⟩

/-- 不可推导闭句由 seeded 典范模型给出真实反模型。 -/
theorem exists_countermodel_of_not_derives
    {σ : Signature.{u, v, w}} [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ)
    (sentence : Sentence (HSignature σ))
    (hNotDerives : ¬ Derives T [] sentence) :
    ∃ M : Structure.{u, max u v, w, max v w} (HSignature σ),
      Theory.Models M T ∧ ¬ sentence.TrueIn M := by
  let result :=
    Construction.refutation_result
      background schedule sentence hNotDerives
  have hModels :
      Theory.Models (CanonicalModel.model result) T :=
    CanonicalModel.models_background result
  have hNegCandidate : result.candidate (.neg sentence) :=
    Construction.refutation_result_contains_neg
      background schedule sentence hNotDerives
  have hNegSatisfies :
      Formula.satisfies (CanonicalModel.canonical_env result)
        (.neg sentence) :=
    (CanonicalModel.truth_lemma result (.neg sentence)).mpr hNegCandidate
  exact
    ⟨CanonicalModel.model result, hModels, by
      simpa [Formula.TrueIn, CanonicalModel.canonical_env,
        Formula.satisfies] using hNegSatisfies⟩

/-- 无见证背景理论的强完备性。 -/
theorem strong_completeness {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)} (schedule : Schedule σ)
    (hAvoids :
      ∀ {sentence : Sentence (HSignature σ)}, T sentence →
        ∀ sort index, ¬ Formula.usesWitness sort index sentence)
    {sentence : Sentence (HSignature σ)}
    (hEntails :
      Theory.SemanticallyEntails.{u, max u v, w, max v w}
        T sentence) :
    Derives T [] sentence := by
  apply Classical.byContradiction
  intro hNotDerives
  have hConsistent : Derives.Consistent T (free := []) [] := by
    intro hFalse
    exact hNotDerives (Derives.falsum_elim hFalse)
  let background : Background T :=
    ⟨hConsistent, hAvoids⟩
  rcases exists_countermodel_of_not_derives
      background schedule sentence hNotDerives with
    ⟨M, hModels, hRefutes⟩
  exact hRefutes (hEntails M hModels)

/-- 闭句推导给出任意固定模型 universe 上的语义蕴涵。 -/
theorem semantically_entails_of_derives
    {τ : Signature.{u, v, w}} {T : Theory τ}
    {sentence : Sentence τ} (hDerives : Derives T [] sentence) :
    Theory.SemanticallyEntails.{u, v, w, x} T sentence :=
  hDerives.semantically_entails

/-- 公平调度下，无见证理论的语义蕴涵与推导等价。 -/
theorem semantically_entails_iff_derives
    {σ : Signature.{u, v, w}} [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)} (schedule : Schedule σ)
    (hAvoids :
      ∀ {sentence : Sentence (HSignature σ)}, T sentence →
        ∀ sort index, ¬ Formula.usesWitness sort index sentence)
    {sentence : Sentence (HSignature σ)} :
    Theory.SemanticallyEntails.{u, max u v, w, max v w} T sentence ↔
      Derives T [] sentence := by
  constructor
  · exact strong_completeness schedule hAvoids
  · exact semantically_entails_of_derives

/-- 公平调度下，无见证理论一致当且仅当它具有典范 universe 中的模型。 -/
theorem consistent_iff_exists_model
    {σ : Signature.{u, v, w}} [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)} (schedule : Schedule σ)
    (hAvoids :
      ∀ {sentence : Sentence (HSignature σ)}, T sentence →
        ∀ sort index, ¬ Formula.usesWitness sort index sentence) :
    Derives.Consistent T (free := []) [] ↔
      ∃ M : Structure.{u, max u v, w, max v w} (HSignature σ),
        Theory.Models M T := by
  constructor
  · intro hConsistent
    exact exists_model_of_background ⟨hConsistent, hAvoids⟩ schedule
  · rintro ⟨M, hModels⟩ hFalse
    have hSatisfiesFalse :=
      hFalse.sound hModels Env.empty (by
        intro formula hFormula
        cases hFormula)
    simp [Formula.satisfies] at hSatisfiesFalse

end Henkin

/-! ## 原签名上的强完备性终点 -/

open HenkinSignature

/-- 任意原签名理论在公平 Henkin 调度下满足强完备性。 -/
theorem strong_completeness {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory σ} (schedule : Henkin.Schedule σ)
    {sentence : Sentence σ}
    (hEntails :
      Theory.SemanticallyEntails.{u, v, w, max v w} T sentence) :
    Derives T [] sentence := by
  apply Derives.lowerHenkin
  exact Henkin.strong_completeness schedule
    (fun hSentence => liftTheory_avoids hSentence)
    (semanticallyEntails_lift hEntails)

/-- 公平 Henkin 调度下，原签名语义蕴涵与标准 Hilbert 推导等价。 -/
theorem semantically_entails_iff_derives
    {σ : Signature.{u, v, w}} [DecidableEq σ.SortSymbol]
    {T : Theory σ} (schedule : Henkin.Schedule σ)
    {sentence : Sentence σ} :
    Theory.SemanticallyEntails.{u, v, w, max v w} T sentence ↔
      Derives T [] sentence := by
  constructor
  · exact strong_completeness schedule
  · exact Henkin.semantically_entails_of_derives

/-- 原签名上一致的理论在每个排序上都有由自然数满射枚举的模型。 -/
theorem enumerated_model_m {σ : Signature.{u,v,w}} [DecidableEq σ.SortSymbol] {T : Theory σ}
    (schedule : Henkin.Schedule σ) (hc : Derives.Consistent T (free := []) []) :
    ∃ M : Structure.{u,v,w,max v w} σ, Theory.Models M T ∧
      ∃ E : ∀ s, Nat → M.Carrier s, ∀ s, Function.Surjective (E s) := by
  have cons : Derives.Consistent (liftTheory T) (free := []) [] := fun d => hc (Derives.lowerHenkin d)
  obtain_dep ⟨M, hm, E, enum⟩ := Henkin.enumerated_background_m ⟨cons, fun h => liftTheory_avoids h⟩ schedule
  exact ⟨henkinReduct M, models_henkinReduct hm, E, enum⟩

/-- 公平 Henkin 调度下，原签名理论一致当且仅当它具有典范 universe 中的模型。 -/
theorem consistent_iff_exists_model
    {σ : Signature.{u, v, w}} [DecidableEq σ.SortSymbol]
    {T : Theory σ} (schedule : Henkin.Schedule σ) :
    Derives.Consistent T (free := []) [] ↔
      ∃ M : Structure.{u, v, w, max v w} σ, Theory.Models M T := by
  constructor
  · intro hConsistent
    obtain_dep ⟨M, hM, _⟩ := enumerated_model_m schedule hConsistent
    exact ⟨M, hM⟩
  · rintro ⟨M, hModels⟩ hFalse
    have hSatisfiesFalse :=
      hFalse.sound hModels Env.empty (by
        intro formula hFormula
        cases hFormula)
    simp [Formula.satisfies] at hSatisfiesFalse

end Completeness
end FirstOrder
end Logic
end YesMetaZFC
