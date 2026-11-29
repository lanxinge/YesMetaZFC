import YesMetaZFC.Model.Henkin.StrongCompleteness
import YesMetaZFC.Model.SetTheory.CountableSyntax
import YesMetaZFC.Model.SetTheory.ProjectExtensional
import YesMetaZFC.Model.SetTheory.ProjectSoundness

/-! # 原 Project 闭句的强完备性

纯隶属语言的 Henkin 模型由原外延性推出 Project 模型合同。
因此，只量化对象域在 `Type` 中的模型就足以刻画原推导。
-/

namespace YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics

/-- 在所有小模型中成立的原闭句可在同一理论中推导。 -/
theorem complete_l {T : Project.Theory} (hExt : Project.Derives T Axioms.extensionality)
    {s : Project.Sentence} (h : SetTheory.SemanticallyEntails.{0} T s) :
    Project.Derives T s := by
  apply Logic.FirstOrder.Completeness.strong_completeness
    (Automation.SyntaxNatCoding.schedule pure_symbols_l)
  intro M hM
  have ext := extensional_iff_l.mp (Logic.FirstOrder.Derives.semantically_entails hExt M hM)
  exact (sentence_correct ext s).mpr (h (reduct M) ((models_iff ext T).mp hM))

/-- 外延性可推导时，小模型的语义蕴涵与原 Project 推导等价。 -/
theorem entails_iff_derives_l {T : Project.Theory} (hExt : Project.Derives T Axioms.extensionality)
    {s : Project.Sentence} : SetTheory.SemanticallyEntails.{0} T s ↔ Project.Derives T s :=
  ⟨complete_l hExt, fun h _ hM => sound_l hM h⟩

/-- 任意不可推导的原闭句都在同一理论的某个小模型中失效。 -/
theorem not_derives_iff_countermodel_l {T : Project.Theory}
    (hExt : Project.Derives T Axioms.extensionality) {s : Project.Sentence} :
    (¬ Project.Derives T s) ↔
      ∃ M : SetTheory.Structure.{0}, M.Models T ∧ ¬ M.SatisfiesSentence s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (complete_l hExt fun M hM => Classical.byContradiction fun hs => hn ⟨M, hM, hs⟩)
  · rintro ⟨M, hM, hn⟩ h
    exact hn (sound_l hM h)

end YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics
