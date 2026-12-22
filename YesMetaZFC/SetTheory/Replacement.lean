import YesMetaZFC.SetTheory.Collection
import YesMetaZFC.Model.SetTheory.FunctionSemantics
import YesMetaZFC.SetTheory.Separation
/-!
# 函数式替换的语义接口
ZF 当前以全收集加全分离为公理呈现。本文件把二者组合成精确函数像集，供递归、
函数图与后续替换论证直接消费。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace BinaryImageEmbedding
/-- 像集成员公式中，原二元模式的输出、输入与参数位置。 -/
noncomputable defₛ body {parameterCount} :
    Fin (parameterCount + 2) → Fin (parameterCount + 3) :=
  Fin.cases 1 <| Fin.cases 0 fun parameter =>
    ⟨parameter.val + 3, by omega⟩
end BinaryImageEmbedding
namespace Definitional.Project.BinarySchema
/-- 给定源集参数后，`output` 属于二元模式在源集上的关系像。 -/
noncomputable defₛ imageMembership {parameterCount} (schema : BinarySchema parameterCount) :
    UnarySchema (parameterCount + 1) where
  code := closedₛ
    Definitional.Project.Formula.existsMem (.bound 1) <|
      schema.code.erase.rename BinaryImageEmbedding.body
end BinarySchema
end Project
end Definitional
namespace Definitional.Project.Formula
private theoremₛ reindex_binaryImageBody {ℳ : Structure.{u}}
    {parameterCount : Nat} (env : Env ℳ parameterCount) (source output input : ℳ.Domain) : (((env.push source).push output).push input).reindex
        (BinaryImageEmbedding.body (parameterCount := parameterCount)) = (env.push input).push output := by
  rw [Env.mk.injEq]
  constructor
  · rowₛ
  · rfl
/-- 关系像成员模式与纸面的“存在源元素映到该输出”一致。 -/

theoremₛ satisfies_imageMembership_iff .. (env) (schema : Definitional.Project.BinarySchema parameterCount) (source output) :
    schema.imageMembership.denote (env.push source) output ↔
      ∃ input, ℳ.mem input source ∧
        schema.denote env input output := by
  simp only [schema_eval, Definitional.Project.BinarySchema.imageMembership, satisfies_existsMem_iff]
  constructor
  · rintro ⟨input, hInput, hBody⟩
    refine ⟨input, hInput, ?_⟩
    rw [satisfies_rename] at hBody
    simpa only [reindex_binaryImageBody] using! hBody
  · rintro ⟨input, hInput, hBody⟩
    refine ⟨input, hInput, ?_⟩
    rw [satisfies_rename]
    simpa only [reindex_binaryImageBody] using! hBody
end Formula
end Project
end Definitional
namespace ZF
/--
在给定源集上全定义且单值的二元模式有精确像集。
这就是当前“收集 + 分离”公理呈现下可直接使用的函数式替换接口。
-/
theoremₛ exists_functionalImageOn {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {parameterCount : Nat} (schema : Definitional.Project.BinarySchema parameterCount) (env : Env ℳ parameterCount) (source : ℳ.Domain)
    (hTotal : ∀ input, ℳ.mem input source →
      ∃ output, schema.denote env input output) (hUnique : ∀ input, ℳ.mem input source → ∀ first second,
      schema.denote env input first →
      schema.denote env input second →
      first = second) :
    ∃ image, ∀ output,
      ℳ.mem output image ↔
        ∃ input, ℳ.mem input source ∧
          schema.denote env input output := by
  rcases (fillₛ SetTheory.ZF.collection_exists_d via []) with
    ⟨collection, hCollection⟩
  rcases SetTheory.ZF.separation_exists_d hZF schema.imageMembership (env.push source) collection with
    ⟨image, hImage⟩
  refine ⟨image, fun output => ?_⟩
  rw [hImage output,
    Definitional.Project.Formula.satisfies_imageMembership_iff
      env schema source output]
  constructor
  · balance via []
  · rintro ⟨input, hInput, hOutput⟩
    rcases hCollection input hInput with
      ⟨selected, hSelectedMem, hSelected⟩
    have hEq :=
      hUnique input hInput output selected hOutput hSelected
    subst selected
    balance via []
/-- 全定义且全域单值的模式在任意源集上有精确像集。 -/
theoremₛ exists_functionalImage .. (hZF) (schema env source hTotal) (hUnique : ∀ input first second,
      schema.denote env input first →
      schema.denote env input second →
      first = second) :
    ∃ image, ∀ output,
      ℳ.mem output image ↔
        ∃ input, ℳ.mem input source ∧
          schema.denote env input output := fillₛ exists_functionalImageOn via [fun input _ => hUnique input]
end ZF
end SetTheory
end YesMetaZFC
