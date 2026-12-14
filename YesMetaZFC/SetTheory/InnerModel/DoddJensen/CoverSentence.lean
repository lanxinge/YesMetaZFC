import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMeasurable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStatement
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! # Dodd–Jensen 覆盖引理的原语言句子和精确归约

这里固定的是无可测基数内模型下的 K 覆盖版本，而不是另一个带 Prikry 序列的版本。
给出同一句子的语义和可推导性判据；尚需实际排除判据右侧的最小反例。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_covering_d / dj_covering_m () bound in M using k, k.1 :=
  ⟪∀ ω, Formula.satisfies_isOmega_iff(ω) →
    ¬ (∃ κ F, Dj_measure_code_d(ω,κ,F)) → Dj_covers_d(ω)⟫

noncomputable def dj_covering_sentence_l : Sentence :=
  ⟨dj_covering_m, dj_covering_m_freeClosed⟩

theoremₛ dj_covering_read_l (Z : M.Models ZF) :
    M.SatisfiesSentence dj_covering_sentence_l ↔
    (∀ ω, M.IsOmega ω → ¬ Im_measurable_d Z → Dj_covers_d (ZF.modelsKP Z) ω) := by
  constructor
  · intro sat ω hw no
    exact (dj_covering_sat_l (ZF.modelsKP Z) _).mp (sat (fun _ => ω)) ω hw
      (fun code => no ((dj_measurable_iff_l Z hw).mpr code))
  intro all free
  apply (dj_covering_sat_l (ZF.modelsKP Z) _).mpr
  intro ω hw no
  exact all ω hw (fun yes => no ((dj_measurable_iff_l Z hw).mp yes))

private theoremₛ dj_extensionality_l : Derives ZFC Axioms.extensionality := by
  have h := Logic.FirstOrder.Derives.theory_axiom
    (free := []) (Γ := []) (T := fo_theory ZFC)
    (show fo_theory ZFC (fo_sentence Axioms.extensionality) from ⟨_, .zf .extensionality, rfl⟩)
  simpa [Logic.FirstOrder.Formula.fromSentence, Logic.FirstOrder.Renaming.emptyFree] using! h

/-- 原推导核的充要条件。反向只需在任意小模型中排除最小反例，绝不可假设
这些模型在外部良基、传递或有标准自然数。 -/
theoremₛ dj_covering_derives_iff_l :
    Derives ZFC dj_covering_sentence_l ↔
    ∀ (M : Structure.{0}) (C : M.Models ZFC),
      let Z := ZFC.models_zf_l C
      let k := ZF.modelsKP Z
      let I := kp_pair_l k
      ∀ ω μ δ τ X, M.IsOmega ω → ¬ Im_measurable_d Z →
        M.IsInfiniteCardinal I ω μ → M.mem ω μ →
        M.IsHartogsNumber I δ μ → ¬ Dj_failure_d k ω μ τ X := by
  constructor
  · intro proof M C
    dsimp only
    intro ω μ δ τ X hw no
    have sat := FirstOrderSemantics.sound_l C proof
    exact (dj_covers_iff_l C hw).mp ((dj_covering_read_l (ZFC.models_zf_l C)).mp sat ω hw no) μ δ τ X
  intro all
  apply FirstOrderSemantics.complete_l dj_extensionality_l
  intro M C
  apply (dj_covering_read_l (ZFC.models_zf_l C)).mpr
  intro ω hw no
  exact (dj_covers_iff_l C hw).mpr (fun μ δ τ X => all M C ω μ δ τ X hw no)

end YesMetaZFC.SetTheory.InnerModel
