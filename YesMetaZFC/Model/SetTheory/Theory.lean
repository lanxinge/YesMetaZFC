import YesMetaZFC.SetTheory.Definitional.Project
import YesMetaZFC.SetTheory.Theory.Basic
/-!
# 项目原子核理论与语义蕴涵
理论只接收项目原子核的 Jech 句子。旧纯 `∈` 语义只在
`YesMetaZFC.SetTheory.Definitional.Audit` 中作为数学审计层使用。
-/
namespace YesMetaZFC
namespace SetTheory
universe u v
namespace Structure
/-- 一个结构满足项目句子：任意 free 环境下都满足其公式。 -/
defₛ SatisfiesSentence (ℳ : SetTheory.Structure.{v}) (sentence : Definitional.Project.Sentence) : Prop :=
  Definitional.Structure.SatisfiesSentence
    Definitional.Project.kernel ℳ sentence
/-- 项目句子语义通过项目公式的按需解释器读取。 -/
theoremₛ satisfiesSentence_iff (ℳ sentence) :
    ℳ.SatisfiesSentence sentence ↔
      ∀ free : FreeVarId → ℳ.Domain,
        Definitional.Project.Formula.satisfies ({ bound := Fin.elim0, free := free } : Env ℳ 0)
          sentence.formula := by
  rfl
/-- 一个外延隶属结构满足项目理论中的全部句子。 -/
defₛ Models (ℳ) (theory : Theory) : Prop :=
  Extensional ℳ ∧
    ∀ sentence, theory sentence → ℳ.SatisfiesSentence sentence
end Structure
/-- 固定模型 universe 的项目原子核语义蕴涵。 -/
def SemanticallyEntails (theory : Theory) (target : Definitional.Project.Sentence) : Prop :=
  ∀ ℳ : Structure.{v}, ℳ.Models theory → ℳ.SatisfiesSentence target
scoped infix:50 " ⊨ₛ " => SemanticallyEntails
namespace Theory
theoremₛ entails_of_mem {theory}
    {target} (hTarget : theory target) :
    SemanticallyEntails.{v} theory target := by
  intro ℳ hModels
  balance [hModels.2]
theoremₛ entails_weaken {strong weak}
    {target} (hSubset : ∀ sentence, weak sentence → strong sentence) (hEntails : SemanticallyEntails.{v} weak target) :
    SemanticallyEntails.{v} strong target := by
  intro ℳ hModels
  apply hEntails ℳ
  refine ⟨hModels.1, ?_⟩
  intro sentence hSentence
  balance [hModels.2, hSubset]
end Theory
end SetTheory
end YesMetaZFC
