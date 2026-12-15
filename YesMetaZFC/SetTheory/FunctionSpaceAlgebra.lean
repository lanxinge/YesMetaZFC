import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.TaggedUnionConstruction
import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.Tactic.Witness.Standard
/-!
# 函数集的代数等势
本层收集基数指数律所需的模型内部函数集双射。所有变换都先由对象语言可定义关系生成
真正的集合编码函数图，再证明这些图在相应函数集之间构成双射。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- 把并定义域上的函数拆成两个限制函数，并编码为有序对。 -/
noncomputable def IsFunctionDomainSplit {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (left right input output : ℳ.Domain) : Prop :=
  ∃ leftFunction rightFunction,
    ℳ.IsRestrictionOf 𝕀 leftFunction input left ∧
      ℳ.IsRestrictionOf 𝕀 rightFunction input right ∧
        𝕀.Codes output leftFunction rightFunction
/-- `function` 是 `input` 的左坐标投影函数。 -/
noncomputable def IsLeftFunctionProjection {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (function input source left : ℳ.Domain) : Prop :=
  ℳ.IsSetFunctionFromTo 𝕀 function source left ∧
    ∀ argument leftValue,
      ℳ.PairMember 𝕀 argument leftValue function ↔
        ∃ productValue rightValue,
          ℳ.PairMember 𝕀 argument productValue input ∧
            𝕀.Codes productValue leftValue rightValue
/-- `function` 是 `input` 的右坐标投影函数。 -/
noncomputable def IsRightFunctionProjection {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (function input source right : ℳ.Domain) : Prop :=
  ℳ.IsSetFunctionFromTo 𝕀 function source right ∧
    ∀ argument rightValue,
      ℳ.PairMember 𝕀 argument rightValue function ↔
        ∃ productValue leftValue,
          ℳ.PairMember 𝕀 argument productValue input ∧
            𝕀.Codes productValue leftValue rightValue
/-- 把函数的左右坐标投影编码为一个有序对。 -/
noncomputable def IsFunctionCodomainSplit {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (source left right input output : ℳ.Domain) : Prop :=
  ∃ leftFunction rightFunction,
    ℳ.IsLeftFunctionProjection 𝕀
      leftFunction input source left ∧
    ℳ.IsRightFunctionProjection 𝕀
      rightFunction input source right ∧
    𝕀.Codes output leftFunction rightFunction
/-- `sectionFunction` 是平坦函数在固定右坐标处的截面函数。 -/
noncomputable def IsFunctionSection {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sectionFunction flat left base rightValue : ℳ.Domain) : Prop :=
  ℳ.IsSetFunctionFromTo 𝕀 sectionFunction left base ∧
    ∀ leftValue output,
      ℳ.PairMember 𝕀 leftValue output sectionFunction ↔
        ∃ productValue,
          𝕀.Codes productValue leftValue rightValue ∧
            ℳ.PairMember 𝕀 productValue output flat
/-- `output` 是嵌套函数 `input` 的展平函数。 -/
noncomputable def IsFunctionUncurrying {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (input output product base : ℳ.Domain) : Prop :=
  ℳ.IsSetFunctionFromTo 𝕀 output product base ∧
    ∀ productValue value,
      ℳ.PairMember 𝕀 productValue value output ↔
        ∃ leftValue rightValue innerFunction,
          𝕀.Codes productValue leftValue rightValue ∧
            ℳ.PairMember 𝕀 rightValue innerFunction input ∧
              ℳ.PairMember 𝕀 leftValue value innerFunction
end Structure
namespace Definitional
namespace Project
namespace BinarySchema
/-- 把目标集中的一个值映为相应的常值函数。 -/
noncomputable def constantFunctionValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .conj (Formula.isFunctionFromTo 𝒞 (.bound 0) (.bound 2) (.bound 3)) <|
    .forallE <| .forallE <| .iff (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 2)) <|
      .conj (.mem (.bound 1) (.bound 4)) (Formula.extensionalEq (.bound 0) (.bound 3))
/-- 在固定坐标处求一个函数族成员的值。 -/
noncomputable def familyEvaluationValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .existsE <| .conj (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 0) (.bound 3)) (Formula.orderedPairMem 𝒞 (.bound 4) (.bound 1) (.bound 0))
/-- 并定义域函数拆分的值关系。 -/
noncomputable def splitFunctionDomainValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .existsE <| .existsE <|
    .conj (Formula.isRestriction 𝒞 (.bound 1) (.bound 3) (.bound 4)) <|
    .conj (Formula.isRestriction 𝒞 (.bound 0) (.bound 3) (.bound 5)) (𝒞.code (.bound 2) (.bound 1) (.bound 0))
/-- 从取值于笛卡尔积的函数中读取左坐标。 -/
noncomputable def leftFunctionProjectionValue (𝒞 : OrderedPairConvention) : BinarySchema 1 where
  code := closedₛ .existsE <| .existsE <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 1) (.bound 4)) (𝒞.code (.bound 1) (.bound 2) (.bound 0))
/-- 从取值于笛卡尔积的函数中读取右坐标。 -/
noncomputable def rightFunctionProjectionValue (𝒞 : OrderedPairConvention) : BinarySchema 1 where
  code := closedₛ .existsE <| .existsE <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 1) (.bound 4)) (𝒞.code (.bound 1) (.bound 0) (.bound 2))
/-- 逐点合并两个函数的值为笛卡尔积编码。 -/
noncomputable def combineFunctionCoordinatesValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .existsE <| .existsE <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 1) (.bound 4)) <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 0) (.bound 5)) (𝒞.code (.bound 2) (.bound 1) (.bound 0))
/-- 从嵌套函数读取展平后的单点值。 -/
noncomputable def uncurriedFunctionValue (𝒞 : OrderedPairConvention) : BinarySchema 1 where
  code := closedₛ .existsE <| .existsE <| .existsE <|
    .conj (𝒞.code (.bound 4) (.bound 2) (.bound 1)) <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 5)) (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 3) (.bound 0))
/-- 从平坦函数读取固定右坐标截面上的单点值。 -/
noncomputable def functionSectionValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .existsE <| .conj (𝒞.code (.bound 0) (.bound 2) (.bound 4)) (Formula.orderedPairMem 𝒞 (.bound 0) (.bound 1) (.bound 3))
end BinarySchema
namespace Formula
/-- 左坐标投影函数的对象语言刻画。 -/
noncomputable def isLeftFunctionProjection (𝒞 : OrderedPairConvention) {depth : Nat} (function input source left : Term depth) : Formula 1 depth :=
  .conj (isFunctionFromTo 𝒞 function source left) <|
    .forallE <| .forallE <| .iff (orderedPairMem 𝒞 (.bound 1) (.bound 0) function.weaken.weaken) <|
      .existsE <| .existsE <| .conj (orderedPairMem 𝒞 (.bound 3) (.bound 1) input.weaken.weaken.weaken.weaken) (𝒞.code (.bound 1) (.bound 2) (.bound 0))
derive_free_closed isLeftFunctionProjection
/-- 右坐标投影函数的对象语言刻画。 -/
noncomputable def isRightFunctionProjection (𝒞 : OrderedPairConvention) {depth : Nat} (function input source right : Term depth) : Formula 1 depth :=
  .conj (isFunctionFromTo 𝒞 function source right) <|
    .forallE <| .forallE <| .iff (orderedPairMem 𝒞 (.bound 1) (.bound 0) function.weaken.weaken) <|
      .existsE <| .existsE <| .conj (orderedPairMem 𝒞 (.bound 3) (.bound 1) input.weaken.weaken.weaken.weaken) (𝒞.code (.bound 1) (.bound 0) (.bound 2))
derive_free_closed isRightFunctionProjection
/-- 平坦函数在固定右坐标处的截面函数公式。 -/
noncomputable def isFunctionSection (𝒞 : OrderedPairConvention) {depth : Nat} (sectionFunction flat left base rightValue : Term depth) : Formula 1 depth :=
  .conj (isFunctionFromTo 𝒞 sectionFunction left base) <|
    .forallE <| .forallE <| .iff (orderedPairMem 𝒞 (.bound 1) (.bound 0) sectionFunction.weaken.weaken) <|
      .existsE <| .conj (𝒞.code (.bound 0) (.bound 2) rightValue.weaken.weaken.weaken) (orderedPairMem 𝒞 (.bound 0) (.bound 1) flat.weaken.weaken.weaken)
derive_free_closed isFunctionSection
/-- 嵌套函数展平公式。 -/
noncomputable def isFunctionUncurrying (𝒞 : OrderedPairConvention) {depth : Nat} (input output product base : Term depth) : Formula 1 depth :=
  .conj (isFunctionFromTo 𝒞 output product base) <|
    .forallE <| .forallE <| .iff (orderedPairMem 𝒞 (.bound 1) (.bound 0) output.weaken.weaken) <|
      .existsE <| .existsE <| .existsE <|
        .conj (𝒞.code (.bound 4) (.bound 2) (.bound 1)) <|
        .conj (orderedPairMem 𝒞 (.bound 1) (.bound 0) input.weaken.weaken.weaken.weaken.weaken) (orderedPairMem 𝒞 (.bound 2) (.bound 3) (.bound 0))
derive_free_closed isFunctionUncurrying
end Formula
namespace BinarySchema
/-- 把左右投影函数编码为输出有序对。 -/
noncomputable def splitFunctionCodomainValue (𝒞 : OrderedPairConvention) : BinarySchema 3 where
  code := closedₛ .existsE <| .existsE <|
    .conj (Formula.isLeftFunctionProjection 𝒞 (.bound 1) (.bound 3) (.bound 4) (.bound 5)) <|
    .conj (Formula.isRightFunctionProjection 𝒞 (.bound 0) (.bound 3) (.bound 4) (.bound 6)) (𝒞.code (.bound 2) (.bound 1) (.bound 0))
/-- 固定平坦函数后，把右坐标映到相应截面函数。 -/
noncomputable def functionSection (𝒞 : OrderedPairConvention) : BinarySchema 3 where
  code := closedₛ Formula.isFunctionSection 𝒞 (.bound 0) (.bound 2) (.bound 3) (.bound 4) (.bound 1)
/-- 把嵌套函数整体展平。 -/
noncomputable def uncurryFunctionValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ Formula.isFunctionUncurrying 𝒞 (.bound 1) (.bound 0) (.bound 2) (.bound 3)
end BinarySchema
namespace Formula
/-- 常值函数族映射模式的纸面解释。 -/
theoremₛ denote_constantFunctionValue_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ) (env : Env ℳ 2) (input output : ℳ.Domain) :
    (BinarySchema.constantFunctionValue 𝒞).denote
        env input output ↔
      ℳ.IsSetFunctionFromTo 𝕀
          output (env.bound 0) (env.bound 1) ∧
        ∀ argument value,
          ℳ.PairMember 𝕀 argument value output ↔
            ℳ.mem argument (env.bound 0) ∧
              value = input := by
  simp only [BinarySchema.constantFunctionValue,
    schema_eval, satisfies_conj_iff,
    satisfies_isFunctionFromTo_iff 𝕀 hExt,
    satisfies_forall_iff, satisfies_iff_iff,
    satisfies_orderedPairMem_iff 𝕀,
    satisfies_mem_iff,
    satisfies_extensionalEq_iff_eq hExt,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push]
  rfl
/-- 函数族固定坐标求值模式的纸面解释。 -/
theoremₛ denote_familyEvaluationValue_iff
    .. (𝕀 env) (row output : ℳ.Domain) :
    (BinarySchema.familyEvaluationValue 𝒞).denote
        env row output ↔
      ∃ function,
        ℳ.PairMember 𝕀 row function (env.bound 0) ∧
          ℳ.PairMember 𝕀 (env.bound 1) output function := by
  simp only [BinarySchema.familyEvaluationValue,
    schema_eval, satisfies_exists_iff,
    satisfies_conj_iff, satisfies_orderedPairMem_iff 𝕀,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push]
  rfl
/-- 左坐标投影值关系的纸面解释。 -/
theoremₛ denote_leftFunctionProjectionValue_iff
    .. (𝕀) (env : Env ℳ 1) (argument output : ℳ.Domain) :
    (BinarySchema.leftFunctionProjectionValue 𝒞).denote
        env argument output ↔
      ∃ productValue rightValue,
        ℳ.PairMember 𝕀 argument productValue (env.bound 0) ∧
          𝕀.Codes productValue output rightValue := by
  simp only [BinarySchema.leftFunctionProjectionValue,
    schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push]
  rfl
/-- 右坐标投影值关系的纸面解释。 -/
theoremₛ denote_rightFunctionProjectionValue_iff
    .. (𝕀 env argument output) :
    (BinarySchema.rightFunctionProjectionValue 𝒞).denote
        env argument output ↔
      ∃ productValue leftValue,
        ℳ.PairMember 𝕀 argument productValue (env.bound 0) ∧
          𝕀.Codes productValue leftValue output := by
  simp only [BinarySchema.rightFunctionProjectionValue,
    schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push]
  rfl
/-- 逐点合并值关系的纸面解释。 -/
theoremₛ denote_combineFunctionCoordinatesValue_iff
    .. (𝕀 env argument output) :
    (BinarySchema.combineFunctionCoordinatesValue 𝒞).denote
        env argument output ↔
      ∃ leftValue rightValue,
        ℳ.PairMember 𝕀 argument leftValue (env.bound 0) ∧
        ℳ.PairMember 𝕀 argument rightValue (env.bound 1) ∧
        𝕀.Codes output leftValue rightValue := by
  simp only [BinarySchema.combineFunctionCoordinatesValue,
    schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push, Term.eval_bound_five_push]
  rfl
/-- 展平单点值关系的纸面解释。 -/
theoremₛ denote_uncurriedFunctionValue_iff
    .. (𝕀 env) (productValue output : ℳ.Domain) :
    (BinarySchema.uncurriedFunctionValue 𝒞).denote
        env productValue output ↔
      ∃ leftValue rightValue innerFunction,
        𝕀.Codes productValue leftValue rightValue ∧
          ℳ.PairMember 𝕀 rightValue innerFunction (env.bound 0) ∧
            ℳ.PairMember 𝕀 leftValue output innerFunction := by
  simp only [BinarySchema.uncurriedFunctionValue,
    schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push, Term.eval_bound_five_push]
  rfl
/-- 截面单点值关系的纸面解释。 -/
theoremₛ denote_functionSectionValue_iff
    .. (𝕀 env) (leftValue output : ℳ.Domain) :
    (BinarySchema.functionSectionValue 𝒞).denote
        env leftValue output ↔
      ∃ productValue,
        𝕀.Codes productValue leftValue (env.bound 1) ∧
          ℳ.PairMember 𝕀 productValue output (env.bound 0) := by
  simp only [BinarySchema.functionSectionValue,
    schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push]
  rfl
/-- 截面函数公式与纸面语义一致。 -/
theoremₛ satisfies_isFunctionSection_iff
    .. {𝒞} (𝕀 hExt)
    {depth} (env : Env ℳ depth) (sectionFunction flat left base rightValue : Term depth) :
    satisfies env (isFunctionSection 𝒞 sectionFunction flat left base rightValue) ↔
      ℳ.IsFunctionSection 𝕀 (sectionFunction.eval env) (flat.eval env) (left.eval env) (base.eval env) (rightValue.eval env) := by
  simp only [isFunctionSection, Structure.IsFunctionSection,
    satisfies_conj_iff, satisfies_forall_iff,
    satisfies_iff_iff, satisfies_exists_iff,
    satisfies_isFunctionFromTo_iff 𝕀 hExt,
    satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push,
     Definitional.Term.eval_weaken]
/-- 展平函数公式与纸面语义一致。 -/
theoremₛ satisfies_isFunctionUncurrying_iff
    .. {𝒞} (𝕀 hExt)
    {depth} (env) (input output product base : Term depth) :
    satisfies env (isFunctionUncurrying 𝒞 input output product base) ↔
      ℳ.IsFunctionUncurrying 𝕀 (input.eval env) (output.eval env) (product.eval env) (base.eval env) := by
  simp only [isFunctionUncurrying, Structure.IsFunctionUncurrying,
    satisfies_conj_iff, satisfies_forall_iff,
    satisfies_iff_iff, satisfies_exists_iff,
    satisfies_isFunctionFromTo_iff 𝕀 hExt,
    satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push,
     Definitional.Term.eval_weaken]
/-- 截面函数 schema 的纸面解释。 -/
theoremₛ denote_functionSection_iff
    .. (𝕀 hExt) (env : Env ℳ 3) (rightValue sectionFunction : ℳ.Domain) :
    (BinarySchema.functionSection 𝒞).denote
        env rightValue sectionFunction ↔
      ℳ.IsFunctionSection 𝕀
        sectionFunction (env.bound 0) (env.bound 1) (env.bound 2) rightValue := by
  simpa [BinarySchema.functionSection, schema_eval,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push] using!
      satisfies_isFunctionSection_iff 𝕀 hExt ((env.push rightValue).push sectionFunction) (.bound 0) (.bound 2) (.bound 3) (.bound 4) (.bound 1)
/-- 整体展平 schema 的纸面解释。 -/
theoremₛ denote_uncurryFunctionValue_iff
    {ℳ} {𝒞} (𝕀 hExt env input output) :
    (BinarySchema.uncurryFunctionValue 𝒞).denote
        env input output ↔
      ℳ.IsFunctionUncurrying 𝕀
        input output (env.bound 0) (env.bound 1) := by
  simpa [BinarySchema.uncurryFunctionValue, schema_eval,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push] using!
      satisfies_isFunctionUncurrying_iff 𝕀 hExt ((env.push input).push output) (.bound 1) (.bound 0) (.bound 2) (.bound 3)
/-- 左坐标投影公式与纸面语义一致。 -/
theoremₛ satisfies_isLeftFunctionProjection_iff
    .. {𝒞} (𝕀 hExt)
    {depth} (env) (function input source left : Term depth) :
    satisfies env (isLeftFunctionProjection 𝒞 function input source left) ↔
      ℳ.IsLeftFunctionProjection 𝕀 (function.eval env) (input.eval env) (source.eval env) (left.eval env) := by
  simp only [isLeftFunctionProjection,
    Structure.IsLeftFunctionProjection, satisfies_conj_iff,
    satisfies_forall_iff, satisfies_iff_iff,
    satisfies_exists_iff,
    satisfies_isFunctionFromTo_iff 𝕀 hExt,
    satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
     Definitional.Term.eval_weaken]
/-- 右坐标投影公式与纸面语义一致。 -/
theoremₛ satisfies_isRightFunctionProjection_iff
    .. {𝒞} (𝕀 hExt)
    {depth} (env) (function input source right : Term depth) :
    satisfies env (isRightFunctionProjection 𝒞 function input source right) ↔
      ℳ.IsRightFunctionProjection 𝕀 (function.eval env) (input.eval env) (source.eval env) (right.eval env) := by
  simp only [isRightFunctionProjection,
    Structure.IsRightFunctionProjection, satisfies_conj_iff,
    satisfies_forall_iff, satisfies_iff_iff,
    satisfies_exists_iff,
    satisfies_isFunctionFromTo_iff 𝕀 hExt,
    satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
     Definitional.Term.eval_weaken]
/-- 值域拆分模式的纸面解释。 -/
theoremₛ denote_splitFunctionCodomainValue_iff
    {ℳ} {𝒞} (𝕀 hExt env input output) :
    (BinarySchema.splitFunctionCodomainValue 𝒞).denote
        env input output ↔
      ℳ.IsFunctionCodomainSplit 𝕀 (env.bound 0) (env.bound 1) (env.bound 2)
        input output := by
  simp only [BinarySchema.splitFunctionCodomainValue,
    schema_eval, Structure.IsFunctionCodomainSplit,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    satisfies_isLeftFunctionProjection_iff 𝕀 hExt,
    satisfies_isRightFunctionProjection_iff 𝕀 hExt,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push, Term.eval_bound_five_push,
    Term.eval_bound_six_push]
  rfl
/-- 并定义域函数拆分模式的纸面解释。 -/
theoremₛ denote_splitFunctionDomainValue_iff
    {ℳ} {𝒞} (𝕀 env input output) :
    (BinarySchema.splitFunctionDomainValue 𝒞).denote
        env input output ↔
      ℳ.IsFunctionDomainSplit 𝕀 (env.bound 0) (env.bound 1) input output := by
  simp only [BinarySchema.splitFunctionDomainValue,
    schema_eval, Structure.IsFunctionDomainSplit,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isRestriction_iff 𝕀,
    𝕀.satisfies_code_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push, Term.eval_bound_five_push]
  rfl
end Formula
end Project
end Definitional
namespace ZF
/-- 把纸面关系在 A 上的限制做成模型内部的函数图。
每个输入只需找一个落在目标集的值，其余候选由单值性识别。 -/
private theorem graph_on_l {M : Structure.{u}} (hZF : M.Models SetTheory.ZF)
    {C : Definitional.Project.OrderedPairConvention} (I : C.Interpretation M)
    {n : Nat} {schema : Definitional.Project.BinarySchema n} {env : Env M n}
    {A B : M.Domain} {R : M.Domain → M.Domain → Prop}
    (hs : ∀ x y, schema.denote env x y ↔ R x y)
    (ht : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ R x y)
    (hu : ∀ x, M.mem x A → ∀ y z, R x y → R x z → y = z) :
    ∃ f, M.IsSetFunctionFromTo I f A B ∧ ∀ x y, M.PairMember I x y f ↔ M.mem x A ∧ R x y := by
  have total (x) (hx : M.mem x A) : ∃ y, schema.denote env x y := by
    obtain ⟨y, _, hy⟩ := ht x hx
    exact ⟨y, (hs x y).mpr hy⟩
  have target (x y) (hx : M.mem x A) (hy : schema.denote env x y) : M.mem y B := by
    obtain ⟨z, hz, hr⟩ := ht x hx
    rwa [hu x hx y z ((hs x y).mp hy) hr]
  obtain ⟨f, hf, hp⟩ := exists_setFunctionFromTo_of_denote hZF I schema env total
    (fun x hx y z hy hz => hu x hx y z ((hs x y).mp hy) ((hs x z).mp hz)) target
  exact ⟨f, hf, fun x y => (hp x y).trans (and_congr_right fun _ => hs x y)⟩

/-- 若关系本身已限定输入，就可直接用原关系刻画图的全部有序对。 -/
private theorem graph_of_spec_l {M : Structure.{u}} (hZF : M.Models SetTheory.ZF)
    {C : Definitional.Project.OrderedPairConvention} (I : C.Interpretation M)
    {n : Nat} {schema : Definitional.Project.BinarySchema n} {env : Env M n}
    {A B : M.Domain} {R : M.Domain → M.Domain → Prop}
    (hs : ∀ x y, schema.denote env x y ↔ R x y)
    (hd : ∀ x y, R x y → M.mem x A)
    (ht : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ R x y)
    (hu : ∀ x y z, R x y → R x z → y = z) :
    ∃ f, M.IsSetFunctionFromTo I f A B ∧ ∀ x y, M.PairMember I x y f ↔ R x y := by
  obtain ⟨f, hf, hp⟩ := graph_on_l hZF I hs ht (fun x _ => hu x)
  exact ⟨f, hf, fun x y => (hp x y).trans ⟨And.right, fun h => ⟨hd x y h, h⟩⟩⟩

/-- 同域全函数对每个输入给出相同输出时，两张函数图相等。 -/
private theorem eq_of_outputs_l {M : Structure.{u}} (h : Extensional M)
    {C : Definitional.Project.OrderedPairConvention} {I : C.Interpretation M}
    {A B D f g : M.Domain} (hf : M.IsSetFunctionFromTo I f A B) (hg : M.IsSetFunctionFromTo I g A D)
    (agree : ∀ x y z, M.PairMember I x y f → M.PairMember I x z g → y = z) : f = g := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff h hf.1.1 hg.1.1
  intro x y
  constructor
  · intro hy
    obtain ⟨z, _, hz⟩ := hg.2.2 x (hf.input_mem_of_pairMember hy)
    rwa [agree x y z hy hz]
  · intro hy
    obtain ⟨z, _, hz⟩ := hf.2.2 x (hg.input_mem_of_pairMember hy)
    rwa [← agree x z y hz hy]

/--
非空定义域上的常值函数把目标集模型内部地单射到相应函数集。
-/
theoremₛ exists_constantFunctionInjection
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {space source target : ℳ.Domain} (hSpace : ℳ.IsFunctionSpace 𝕀 space source target) (hSourceNonempty : ∃ argument, ℳ.mem argument source) :
    ∃ map,
      ℳ.IsSetInjectionFromTo 𝕀 map target space := by
  obtain ⟨x, hx⟩ := hSourceNonempty
  let e : Env ℳ 2 := ⟨Fin.cases source (Fin.cases target Fin.elim0), fun _ => source⟩
  have spec := Definitional.Project.Formula.denote_constantFunctionValue_iff 𝕀 hZF.1 e
  apply exists_setInjectionFromTo_of_denote hZF 𝕀
    (Definitional.Project.BinarySchema.constantFunctionValue 𝒞) e
  · intro a ha
    obtainₛ f, hf, hp := ⟪source ↦ a⟫ using 𝕀 via ha
    exact ⟨f, (spec a f).mpr ⟨hf, hp⟩⟩
  · intro a _ f g hf hg
    obtain ⟨F, hp⟩ := (spec a f).mp hf
    obtain ⟨G, hq⟩ := (spec a g).mp hg
    exact Structure.IsSetRelation.eq_of_pairMember_iff hZF.1 F.1.1 G.1.1
      (fun t y => (hp t y).trans (hq t y).symm)
  · intro a f _ hf
    exact (hSpace f).mpr ((spec a f).mp hf).1
  · intro a b f _ _ ha hb
    have h := (((spec a f).mp ha).2 x a).mpr ⟨hx, rfl⟩
    exact ((((spec b f).mp hb).2 x a).mp h).2

/--
对一个共同定义域的函数族，在固定坐标逐点求值得到模型内部函数。
-/
theoremₛ exists_functionFamilyEvaluation
    .. (hZF)
    {𝒞} (𝕀)
    {family familyDomain rows space functionDomain target input} (hFamily :
      ℳ.IsSetFunctionFromTo 𝕀 family familyDomain space) (hRowsSubset :
      ℳ.MemberSubset rows familyDomain) (hSpace :
      ℳ.IsFunctionSpace 𝕀 space functionDomain target) (hInput : ℳ.mem input functionDomain) :
    ∃ evaluation,
      ℳ.IsSetFunctionFromTo 𝕀 evaluation rows target ∧
        ∀ row output,
          ℳ.PairMember 𝕀 row output evaluation ↔
            ℳ.mem row rows ∧
              ∃ function,
                ℳ.PairMember 𝕀 row function family ∧
                  ℳ.PairMember 𝕀 input output function := by
  let e : Env ℳ 2 := ⟨Fin.cases family (Fin.cases input Fin.elim0), fun _ => family⟩
  apply graph_on_l hZF 𝕀 (Definitional.Project.Formula.denote_familyEvaluationValue_iff 𝕀 e)
  · intro x hx
    obtain ⟨f, hf, hxf⟩ := hFamily.2.2 x (hRowsSubset x hx)
    obtain ⟨y, hy, hfy⟩ := ((hSpace f).mp hf).2.2 input hInput
    exact ⟨y, hy, f, hxf, hfy⟩
  · rintro x _ a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    obtain rfl := hFamily.1.2 x f g hf hg
    exact ((hSpace _).mp (hFamily.output_mem_of_pairMember hf)).1.2 input a b ha hb

/--
以函数集为值域的嵌套函数集，与笛卡尔积定义域上的平坦函数集等势。
-/
theoremₛ equinumerous_nestedFunctionSpace
    .. (hZF)
    {𝒞} (𝕀)
    {innerSpace sourceSpace targetSpace left right product base} (hInnerSpace :
      ℳ.IsFunctionSpace 𝕀 innerSpace left base) (hSourceSpace :
      ℳ.IsFunctionSpace 𝕀 sourceSpace right innerSpace) (hProduct :
      ℳ.IsCartesianProduct 𝕀 product left right) (hTargetSpace :
      ℳ.IsFunctionSpace 𝕀 targetSpace product base) :
    ℳ.Equinumerous 𝕀 sourceSpace targetSpace := by
  let env : Env ℳ 2 := ⟨Fin.cases product (Fin.cases base Fin.elim0), fun _ => base⟩
  have flat_spec := Definitional.Project.Formula.denote_uncurryFunctionValue_iff 𝕀 hZF.1 env
  refine_balance [exists_setBijectionFromTo_of_denote,
    Definitional.Project.BinarySchema.uncurryFunctionValue]
  · -- 在有序对 (x,y) 处先读外层的 y，再读内层的 x。
    intro f hf
    have F := (hSourceSpace f).mp hf
    let e : Env ℳ 1 := ⟨fun _ => f, fun _ => f⟩
    have flat : ∃ g, ℳ.IsFunctionUncurrying 𝕀 f g product base := by
      apply graph_of_spec_l hZF 𝕀 (Definitional.Project.Formula.denote_uncurriedFunctionValue_iff 𝕀 e)
      · rintro p _ ⟨x, y, u, hp, hy, hx⟩
        have U := (hInnerSpace u).mp (F.output_mem_of_pairMember hy)
        exact (hProduct p).mpr ⟨x, U.input_mem_of_pairMember hx, y, F.input_mem_of_pairMember hy, hp⟩
      · intro p hp
        obtain ⟨x, hx, y, hy, hxy⟩ := (hProduct p).mp hp
        obtain ⟨u, hu, hfu⟩ := F.2.2 y hy
        obtain ⟨z, hz, huz⟩ := ((hInnerSpace u).mp hu).2.2 x hx
        exact ⟨z, hz, x, y, u, hxy, hfu, huz⟩
      · rintro p a b ⟨x, y, u, hp, hu, ha⟩ ⟨x', y', v, hp', hv, hb⟩
        obtain ⟨rfl, rfl⟩ := 𝕀.injective hp hp'
        obtain rfl := F.1.2 _ _ _ hu hv
        exact ((hInnerSpace _).mp (F.output_mem_of_pairMember hu)).1.2 _ _ _ ha hb
    obtain ⟨g, hg⟩ := flat
    exact ⟨g, (flat_spec f g).mpr hg⟩
  · intro f _ u v hu hv
    obtain ⟨U, hp⟩ := (flat_spec f u).mp hu
    obtain ⟨V, hq⟩ := (flat_spec f v).mp hv
    exact Structure.IsSetRelation.eq_of_pairMember_iff hZF.1 U.1.1 V.1.1
      (fun p z => (hp p z).trans (hq p z).symm)
  · intro f g _ hg
    exact (hTargetSpace g).mpr ((flat_spec f g).mp hg).1
  · -- 展平后相等，先逐个比较截面，再在截面内逐点比较。
    intro u v w hu hv huw hvw
    obtain ⟨W, h₁⟩ := (flat_spec u w).mp huw
    have h₂ := ((flat_spec v w).mp hvw).2
    have U := (hSourceSpace u).mp hu
    have V := (hSourceSpace v).mp hv
    apply eq_of_outputs_l hZF.1 U V
    intro y f g hf hg
    apply eq_of_outputs_l hZF.1
      ((hInnerSpace f).mp (U.output_mem_of_pairMember hf))
      ((hInnerSpace g).mp (V.output_mem_of_pairMember hg))
    intro x a b ha hb
    obtain ⟨p, hp⟩ := 𝕀.total x y
    exact W.1.2 p a b
      ((h₁ p a).mpr ⟨x, y, f, hp, hf, ha⟩) ((h₂ p b).mpr ⟨x, y, g, hp, hg, hb⟩)
  · -- 反向把每个 y 的截面收成函数族。
    intro g hg
    have G := (hTargetSpace g).mp hg
    let e : Env ℳ 3 := ⟨Fin.cases g (Fin.cases left (Fin.cases base Fin.elim0)), fun _ => g⟩
    have section_at (y) (hy : ℳ.mem y right) : ∃ u, ℳ.IsFunctionSection 𝕀 u g left base y := by
      let v : Env ℳ 2 := ⟨Fin.cases g (Fin.cases y Fin.elim0), fun _ => g⟩
      apply graph_of_spec_l hZF 𝕀 (Definitional.Project.Formula.denote_functionSectionValue_iff 𝕀 v)
      · rintro x _ ⟨p, hxy, hp⟩
        obtain ⟨_, hx, _, _, hc⟩ := (hProduct p).mp (G.input_mem_of_pairMember hp)
        rwa [(𝕀.injective hxy hc).1]
      · intro x hx
        obtain ⟨p, hp⟩ := 𝕀.total x y
        obtain ⟨z, hz, hgz⟩ := G.2.2 p ((hProduct p).mpr ⟨x, hx, y, hy, hp⟩)
        exact ⟨z, hz, p, hp, hgz⟩
      · rintro x a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
        obtain rfl := 𝕀.unique hp hq
        exact G.1.2 _ _ _ ha hb
    obtain ⟨f, hf, pairs⟩ := graph_on_l hZF 𝕀 (A := right) (B := innerSpace)
      (Definitional.Project.Formula.denote_functionSection_iff 𝕀 hZF.1 e)
      (fun y hy => by
        obtain ⟨u, hu⟩ := section_at y hy
        exact ⟨u, (hInnerSpace u).mpr hu.1, hu⟩)
      (fun _ _ _ _ hu hv => Structure.IsSetRelation.eq_of_pairMember_iff hZF.1 hu.1.1.1 hv.1.1.1
        (fun x z => (hu.2 x z).trans (hv.2 x z).symm))
    have get (y u) (h : ℳ.PairMember 𝕀 y u f) : ℳ.IsFunctionSection 𝕀 u g left base y :=
      ((pairs y u).mp h).2
    refine ⟨f, (hSourceSpace f).mpr hf, (flat_spec f g).mpr ⟨G, fun p z => ?_⟩⟩
    constructor
    · intro hz
      obtain ⟨x, _, y, hy, hp⟩ := (hProduct p).mp (G.input_mem_of_pairMember hz)
      obtain ⟨u, _, hu⟩ := hf.2.2 y hy
      exact ⟨x, y, u, hp, hu, ((get y u hu).2 x z).mpr ⟨p, hp, hz⟩⟩
    · rintro ⟨x, y, u, hp, hu, hz⟩
      obtain ⟨q, hq, hgz⟩ := ((get y u hu).2 x z).mp hz
      rwa [𝕀.unique hp hq]

/--
取值于笛卡尔积的函数集与两个坐标函数集的笛卡尔积等势。
-/
theoremₛ equinumerous_functionSpaceIntoProduct
    .. (hZF)
    {𝒞} (𝕀)
    {sourceSpace leftSpace rightSpace targetProduct source product left right} (hSourceSpace :
      ℳ.IsFunctionSpace 𝕀 sourceSpace source product) (hLeftSpace :
      ℳ.IsFunctionSpace 𝕀 leftSpace source left) (hRightSpace :
      ℳ.IsFunctionSpace 𝕀 rightSpace source right) (hTargetProduct :
      ℳ.IsCartesianProduct 𝕀 targetProduct leftSpace rightSpace) (hProduct) :
    ℳ.Equinumerous 𝕀 sourceSpace targetProduct := by
  let env : Env ℳ 3 := ⟨Fin.cases source (Fin.cases left (Fin.cases right Fin.elim0)), fun _ => source⟩
  have split := Definitional.Project.Formula.denote_splitFunctionCodomainValue_iff 𝕀 hZF.1 env
  refine_balance [exists_setBijectionFromTo_of_denote,
    Definitional.Project.BinarySchema.splitFunctionCodomainValue]
  · -- 两个坐标从同一个有序对中读出。
    intro f hf
    have F := (hSourceSpace f).mp hf
    let e : Env ℳ 1 := ⟨fun _ => f, fun _ => f⟩
    have coords (x) (hx : ℳ.mem x source) :
        ∃ p a b, ℳ.PairMember 𝕀 x p f ∧ ℳ.mem a left ∧ ℳ.mem b right ∧ 𝕀.Codes p a b := by
      obtain ⟨p, hp, hfp⟩ := F.2.2 x hx
      obtain ⟨a, ha, b, hb, hab⟩ := (hProduct p).mp hp
      exact ⟨p, a, b, hfp, ha, hb, hab⟩
    have fst : ∃ l, ℳ.IsLeftFunctionProjection 𝕀 l f source left := by
      apply graph_of_spec_l hZF 𝕀 (Definitional.Project.Formula.denote_leftFunctionProjectionValue_iff 𝕀 e)
      · rintro _ _ ⟨_, _, hp, _⟩
        exact F.input_mem_of_pairMember hp
      · intro x hx
        obtain ⟨p, a, b, hp, ha, _, hab⟩ := coords x hx
        exact ⟨a, ha, p, b, hp, hab⟩
      · rintro x _ _ ⟨p, _, hp, hu⟩ ⟨q, _, hq, hv⟩
        obtain rfl := F.1.2 x p q hp hq
        exact (𝕀.injective hu hv).1
    have snd : ∃ r, ℳ.IsRightFunctionProjection 𝕀 r f source right := by
      apply graph_of_spec_l hZF 𝕀 (Definitional.Project.Formula.denote_rightFunctionProjectionValue_iff 𝕀 e)
      · rintro _ _ ⟨_, _, hp, _⟩
        exact F.input_mem_of_pairMember hp
      · intro x hx
        obtain ⟨p, a, b, hp, _, hb, hab⟩ := coords x hx
        exact ⟨b, hb, p, a, hp, hab⟩
      · rintro x _ _ ⟨p, _, hp, hu⟩ ⟨q, _, hq, hv⟩
        obtain rfl := F.1.2 x p q hp hq
        exact (𝕀.injective hu hv).2
    obtain ⟨l, hl⟩ := fst
    obtain ⟨r, hr⟩ := snd
    obtain ⟨z, hz⟩ := 𝕀.total l r
    exact ⟨z, (split f z).mpr ⟨l, r, hl, hr, hz⟩⟩
  · intro f _ p q hp hq
    obtain ⟨l, r, hl, hr, hc⟩ := (split f p).mp hp
    obtain ⟨l', r', hl', hr', hc'⟩ := (split f q).mp hq
    obtain rfl := Structure.IsSetRelation.eq_of_pairMember_iff hZF.1 hl.1.1.1 hl'.1.1.1
      (fun x a => (hl.2 x a).trans (hl'.2 x a).symm)
    obtain rfl := Structure.IsSetRelation.eq_of_pairMember_iff hZF.1 hr.1.1.1 hr'.1.1.1
      (fun x b => (hr.2 x b).trans (hr'.2 x b).symm)
    exact 𝕀.unique hc hc'
  · intro f z _ hz
    obtain ⟨l, r, hl, hr, hc⟩ := (split f z).mp hz
    exact (hTargetProduct z).mpr ⟨l, (hLeftSpace l).mpr hl.1, r, (hRightSpace r).mpr hr.1, hc⟩
  · -- 两个函数的投影相同，则每一点的左右坐标分别相同。
    intro f g z hf hg hfz hgz
    obtain ⟨l, r, hl, hr, hc⟩ := (split f z).mp hfz
    obtain ⟨_, _, hl', hr', hc'⟩ := (split g z).mp hgz
    obtain ⟨rfl, rfl⟩ := 𝕀.injective hc hc'
    have F := (hSourceSpace f).mp hf
    have G := (hSourceSpace g).mp hg
    apply eq_of_outputs_l hZF.1 F G
    intro x p q hp hq
    obtain ⟨a, _, b, _, hab⟩ := (hProduct p).mp (F.output_mem_of_pairMember hp)
    obtain ⟨c, _, d, _, hcd⟩ := (hProduct q).mp (G.output_mem_of_pairMember hq)
    have hac := hl.1.1.2 x a c
      ((hl.2 x a).mpr ⟨p, b, hp, hab⟩) ((hl'.2 x c).mpr ⟨q, d, hq, hcd⟩)
    subst c
    obtain rfl := hr.1.1.2 x b d
      ((hr.2 x b).mpr ⟨p, a, hp, hab⟩) ((hr'.2 x d).mpr ⟨q, a, hq, hcd⟩)
    exact 𝕀.unique hab hcd
  · -- 反向逐点配对。单值性只需检查两个坐标。
    intro z hz
    obtain ⟨l, hl, r, hr, hc⟩ := (hTargetProduct z).mp hz
    have L := (hLeftSpace l).mp hl
    have R := (hRightSpace r).mp hr
    let e : Env ℳ 2 := ⟨Fin.cases l (Fin.cases r Fin.elim0), fun _ => l⟩
    obtain ⟨f, F, pairs⟩ := graph_of_spec_l hZF 𝕀 (A := source) (B := product)
      (Definitional.Project.Formula.denote_combineFunctionCoordinatesValue_iff 𝕀 e)
      (fun _ _ ⟨_, _, ha, _, _⟩ => L.input_mem_of_pairMember ha)
      (fun x hx => by
        obtain ⟨a, ha, hxa⟩ := L.2.2 x hx
        obtain ⟨b, hb, hxb⟩ := R.2.2 x hx
        obtain ⟨p, hp⟩ := 𝕀.total a b
        exact ⟨p, (hProduct p).mpr ⟨a, ha, b, hb, hp⟩, a, b, hxa, hxb, hp⟩)
      (fun x _ _ ⟨a, b, ha, hb, hp⟩ ⟨c, d, hc, hd, hq⟩ => by
        obtain rfl := L.1.2 x a c ha hc
        obtain rfl := R.1.2 x b d hb hd
        exact 𝕀.unique hp hq)
    refine ⟨f, (hSourceSpace f).mpr F, (split f z).mpr
      ⟨l, r, ⟨L, fun x a => ?_⟩, ⟨R, fun x b => ?_⟩, hc⟩⟩
    · constructor
      · intro ha
        obtain ⟨b, _, hb⟩ := R.2.2 x (L.input_mem_of_pairMember ha)
        obtain ⟨p, hp⟩ := 𝕀.total a b
        exact ⟨p, b, (pairs x p).mpr ⟨a, b, ha, hb, hp⟩, hp⟩
      · rintro ⟨p, b, h, hp⟩
        obtain ⟨_, _, ha, _, hp'⟩ := (pairs x p).mp h
        rw [(𝕀.injective hp hp').1]
        exact ha
    · constructor
      · intro hb
        obtain ⟨a, _, ha⟩ := L.2.2 x (R.input_mem_of_pairMember hb)
        obtain ⟨p, hp⟩ := 𝕀.total a b
        exact ⟨p, a, (pairs x p).mpr ⟨a, b, ha, hb, hp⟩, hp⟩
      · rintro ⟨p, a, h, hp⟩
        obtain ⟨_, _, _, hb, hp'⟩ := (pairs x p).mp h
        rw [(𝕀.injective hp hp').2]
        exact hb

/--
不交并上的函数集与两个分量函数集的笛卡尔积等势。
-/
theoremₛ equinumerous_functionSpaceOverUnion
    .. (hZF)
    {𝒞} (𝕀)
    {sourceSpace leftSpace rightSpace targetProduct source left right target} (hSourceSpace :
      ℳ.IsFunctionSpace 𝕀 sourceSpace source target) (hLeftSpace :
      ℳ.IsFunctionSpace 𝕀 leftSpace left target) (hRightSpace :
      ℳ.IsFunctionSpace 𝕀 rightSpace right target) (hTargetProduct) (hSourceUnion :
      ℳ.IsUnionOfTwo source left right) (hDisjoint :
      ℳ.IsDisjoint left right) :
    ℳ.Equinumerous 𝕀 sourceSpace targetProduct := by
  let env : Env ℳ 2 := ⟨Fin.cases left (Fin.cases right Fin.elim0), fun _ => left⟩
  have split := Definitional.Project.Formula.denote_splitFunctionDomainValue_iff 𝕀 env
  refine_balance [exists_setBijectionFromTo_of_denote,
    Definitional.Project.BinarySchema.splitFunctionDomainValue]
  · intro f hf
    have F := (hSourceSpace f).mp hf
    obtainₛ l, hl := ⟪f ↾ left⟫ using 𝕀
    obtainₛ r, hr := ⟪f ↾ right⟫ using 𝕀
    obtain ⟨z, hz⟩ := 𝕀.total l r
    exact ⟨z, (split f z).mpr ⟨l, r, hl, hr, hz⟩⟩
  · intro f _ p q hp hq
    obtain ⟨l, r, hl, hr, hc⟩ := (split f p).mp hp
    obtain ⟨_, _, hl', hr', hc'⟩ := (split f q).mp hq
    obtain rfl := hl.eq hZF.1 hl'
    obtain rfl := hr.eq hZF.1 hr'
    exact 𝕀.unique hc hc'
  · intro f z hf hz
    obtain ⟨l, r, hl, hr, hc⟩ := (split f z).mp hz
    have F := (hSourceSpace f).mp hf
    have L := hl.isSetFunctionFromTo F (fun x hx => (hSourceUnion x).mpr (.inl hx))
    have R := hr.isSetFunctionFromTo F (fun x hx => (hSourceUnion x).mpr (.inr hx))
    exact (hTargetProduct z).mpr ⟨l, (hLeftSpace l).mpr L, r, (hRightSpace r).mpr R, hc⟩
  · -- 两块覆盖源集，限制相同就足以逐点比较。
    intro f g z hf hg hfz hgz
    obtain ⟨l, r, hl, hr, hc⟩ := (split f z).mp hfz
    obtain ⟨_, _, hl', hr', hc'⟩ := (split g z).mp hgz
    obtain ⟨rfl, rfl⟩ := 𝕀.injective hc hc'
    have F := (hSourceSpace f).mp hf
    have G := (hSourceSpace g).mp hg
    apply eq_of_outputs_l hZF.1 F G
    intro x y v hy hv
    apply G.1.2 x y v _ hv
    rcases (hSourceUnion x).mp (F.input_mem_of_pairMember hy) with hx | hx
    · exact ((hl'.2 x y).mp ((hl.2 x y).mpr ⟨hx, hy⟩)).2
    · exact ((hr'.2 x y).mp ((hr.2 x y).mpr ⟨hx, hy⟩)).2
  · -- 不交性只用于证明图的并仍是函数。两个子图在各自定义域上就是它的限制。
    intro z hz
    obtain ⟨l, hl, r, hr, hc⟩ := (hTargetProduct z).mp hz
    have L := (hLeftSpace l).mp hl
    have R := (hRightSpace r).mp hr
    obtainₛ f, hu := ⟪l ∪ r⟫
    have F := hu.functionFromTo_of_disjoint hSourceUnion hDisjoint L R
    have restrict {u A : ℳ.Domain} (hd : ℳ.IsDomainOf 𝕀 A u) (hs : ℳ.MemberSubset u f) :
        ℳ.IsRestrictionOf 𝕀 u f A := by
      have incl {x y} : ℳ.PairMember 𝕀 x y u → ℳ.PairMember 𝕀 x y f :=
        fun ⟨p, hp, h⟩ => ⟨p, hp, hs p h⟩
      refine ⟨fun p h => F.1.1 p (hs p h), fun x y => ⟨fun h => ⟨(hd x).mpr ⟨y, h⟩, incl h⟩, ?_⟩⟩
      rintro ⟨hx, hy⟩
      obtain ⟨v, hv⟩ := (hd x).mp hx
      rwa [F.1.2 x y v hy (incl hv)]
    exact ⟨f, (hSourceSpace f).mpr F, (split f z).mpr ⟨l, r,
      restrict L.2.1 (fun p h => (hu p).mpr (.inl h)),
      restrict R.2.1 (fun p h => (hu p).mpr (.inr h)), hc⟩⟩

/-- 空定义域上的函数集与任意单元素集等势。 -/
theoremₛ equinumerous_functionSpaceFromEmpty
    {ℳ} (hZF)
    {𝒞} (𝕀)
    {space source target singleton value} (hSpace) (hSourceEmpty : ∀ member, ¬ ℳ.mem member source)
    (hSingleton : ℳ.IsSingletonOf singleton value) :
    ℳ.Equinumerous 𝕀 space singleton := by
  have empty : ℳ.IsSetFunctionFromTo 𝕀 source source target := by
    simp [Structure.IsSetFunctionFromTo, Structure.IsSetFunction, Structure.IsDomainOf,
      Structure.IsSetRelation, Structure.PairMember, hSourceEmpty]
  have hSpaceSingleton : ℳ.IsSingletonOf space source := by
    intro f
    rw [hSpace f]
    exact ⟨fun F => eq_of_outputs_l hZF.1 F empty
      (fun x _ _ h _ => (hSourceEmpty x (F.input_mem_of_pairMember h)).elim),
      fun h => h.symm ▸ empty⟩
  balance [exists_bijectionBetweenSingletons]

/-- 取值于单元素集的函数集与该单元素集等势。 -/
theoremₛ equinumerous_functionSpaceIntoSingleton
    {ℳ} (hZF)
    {𝒞} (𝕀)
    {space source target value} (hSpace) (hTarget : ℳ.IsSingletonOf target value) :
    ℳ.Equinumerous 𝕀 space target := by
  have hValue : ℳ.mem value target := (hTarget value).mpr rfl
  obtainₛ c, C, _ := ⟪source ↦ value⟫ using 𝕀 via hValue
  have hSpaceSingleton : ℳ.IsSingletonOf space c := by
    intro f
    rw [hSpace f]
    refine ⟨fun F => eq_of_outputs_l hZF.1 F C ?_, fun h => h.symm ▸ C⟩
    intro _ y z hy hz
    exact ((hTarget y).mp (F.output_mem_of_pairMember hy)).trans
      ((hTarget z).mp (C.output_mem_of_pairMember hz)).symm
  balance [exists_bijectionBetweenSingletons]

/-- 非空定义域到空值域的函数集为空，并因而与该空值域等势。 -/
theoremₛ equinumerous_functionSpaceIntoEmpty_of_nonempty
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {space source target : ℳ.Domain} (hSpace : ℳ.IsFunctionSpace 𝕀 space source target) (hSourceNonempty : ∃ member, ℳ.mem member source)
    (hTargetEmpty : ∀ member, ¬ ℳ.mem member target) :
    ℳ.Equinumerous 𝕀 space target := by
  obtain ⟨x, hx⟩ := hSourceNonempty
  have hEq : space = target := by
    apply hZF.1.eq_of_same_members
    intro f
    refine ⟨fun hf => ?_, fun h => (hTargetEmpty f h).elim⟩
    obtain ⟨y, hy, _⟩ := ((hSpace f).mp hf).2.2 x hx
    exact (hTargetEmpty y hy).elim
  subst target
  balance [Structure.Equinumerous.refl]
end ZF
end SetTheory
end YesMetaZFC
