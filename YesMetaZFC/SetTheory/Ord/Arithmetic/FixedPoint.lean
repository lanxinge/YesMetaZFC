import YesMetaZFC.SetTheory.Ord.Arithmetic.Normal
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.Tactic.Witness.Standard
import YesMetaZFC.Tactic.Witness.Let
/-!
# 序数正规函数的不动点
本模块构造从零开始的超限迭代，证明正规序数函数在 `ω` 次迭代的极限处
取得不动点，并将该结论实例化为 epsilon 数及最小 epsilon 数的存在唯一性。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
variable {ℳ : Structure.{u}}
variable {𝒞 : Definitional.Project.OrderedPairConvention}
namespace Structure
/-- 只在序数输入上使用原函数，域外统一取空集。 -/
noncomputable def IsOrdinalTotalization (function : ℳ.Domain → ℳ.Domain → Prop) (input output : ℳ.Domain) : Prop := (ℳ.IsOrdinal input ∧ function input output) ∨
    (¬ ℳ.IsOrdinal input ∧ ∀ value, ¬ ℳ.mem value output)
/-- 从零序数开始迭代序数类函数，极限步取此前值域的并。 -/
noncomputable def IsOrdinalIterationStep (𝕀 : 𝒞.Interpretation ℳ) (function : ℳ.Domain → ℳ.Domain → Prop) (sequence output : ℳ.Domain) : Prop :=
  ℳ.IsZeroSuccessorLimitStep 𝕀 (fun initial => ∀ value, ¬ ℳ.mem value initial) (ℳ.IsOrdinalTotalization function) sequence output
/-- `value` 是从零序数开始迭代 `function` 在 `α` 处的值。 -/
noncomputable def IsOrdinalIteration (𝕀 : 𝒞.Interpretation ℳ) (function : ℳ.Domain → ℳ.Domain → Prop) (α value : ℳ.Domain) : Prop :=
  ℳ.IsRecursionValue 𝕀 (ℳ.IsOrdinalIterationStep 𝕀 function) α value
/-- `α` 是以 `ω` 为底的序数幂不动点。 -/
noncomputable def IsEpsilonNumber (𝕀 : 𝒞.Interpretation ℳ) (ω α : ℳ.Domain) : Prop :=
  ℳ.IsOrdinal α ∧
    ℳ.IsOrdinalExponentiation 𝕀 α ω α
/-- `epsilon` 是最小的以 `ω` 为底的序数幂不动点。 -/
noncomputable def IsEpsilonZero (𝕀 : 𝒞.Interpretation ℳ) (ω epsilon : ℳ.Domain) : Prop :=
  ℳ.IsEpsilonNumber 𝕀 ω epsilon ∧
    ∀ candidate,
      ℳ.IsEpsilonNumber 𝕀 ω candidate →
        epsilon = candidate ∨ ℳ.mem epsilon candidate
end Structure
namespace Definitional
namespace Project
namespace BinarySchema
/-- 从零序数开始反复应用给定二元 schema 的递归算子。 -/
noncomputable def ordinalIterationOperator (𝒞 : OrderedPairConvention)
    {parameterCount : Nat} (function : BinarySchema parameterCount) :
    BinarySchema parameterCount where
  code := closedₛ
    .disj (.conj (Formula.isZeroLengthSequence 𝒞 (.bound 1)) (Formula.isEmpty (.bound 0))) <|
      .disj (.existsE <| .conj (Formula.isSuccessorLengthSequenceWithLast 𝒞 (.bound 2) Term.newest) <|
          .disj (.conj (Formula.isOrdinal Term.newest) <|
              Formula.related function (TermVector.boundParameters parameterCount 3)
                Term.newest (.bound 1)) (.conj (.neg <| Formula.isOrdinal Term.newest) (Formula.isEmpty (.bound 1)))) (Formula.isLimitLengthSequenceWithUnion 𝒞
          (.bound 1) (.bound 0))
/-- 由超限递归得到的序数函数迭代关系。 -/
noncomputable def ordinalIteration (𝒞 : OrderedPairConvention)
    {parameterCount : Nat} (function : BinarySchema parameterCount) :
    BinarySchema parameterCount :=
  transfiniteRecursion 𝒞 (ordinalIterationOperator 𝒞 function)
end BinarySchema
namespace Formula
/-- `value` 是从零序数开始迭代 `function` 在 `α` 处的值。 -/
noncomputable def isOrdinalIteration (𝒞 : OrderedPairConvention)
    {parameterCount depth : Nat} (function : BinarySchema parameterCount) (parameters : TermVector parameterCount depth)
    (α value : Term depth) : Formula 1 depth :=
  related (function.ordinalIteration 𝒞)
    parameters α value
/-- `α` 是以 `ω` 为底的序数幂不动点。 -/
noncomputable def isEpsilonNumber (𝒞 : OrderedPairConvention)
    {depth : Nat} (ω α : Term depth) :
    Formula 1 depth :=
  .conj (isOrdinal α) <|
    isOrdinalExponentiation 𝒞 α ω α
derive_free_closed isEpsilonNumber
/-- `epsilon` 是最小的以 `ω` 为底的序数幂不动点。 -/
noncomputable def isEpsilonZero (𝒞 : OrderedPairConvention)
    {depth : Nat} (ω epsilon : Term depth) :
    Formula 1 depth :=
  .conj (isEpsilonNumber 𝒞 ω epsilon) <|
    .forallE <| .imp (isEpsilonNumber 𝒞 ω.weaken Term.newest) <|
      .disj (extensionalEq epsilon.weaken Term.newest) (.mem epsilon.weaken Term.newest)
end Formula
namespace UnarySchema
/-- 给定 `ω` 后，分离其中的序数幂不动点。 -/
noncomputable def epsilonNumber (𝒞 : OrderedPairConvention) : UnarySchema 1 where
  code := closedₛ
    Formula.isEpsilonNumber 𝒞 (.bound 1) (.bound 0)
end UnarySchema
namespace BinarySchema

theoremₛ denote_ordinalIterationOperator_iff (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount} (env : Env ℳ parameterCount) (function : BinarySchema parameterCount) (sequence output : ℳ.Domain) :
    (function.ordinalIterationOperator 𝒞).denote
        env sequence output ↔
      ℳ.IsOrdinalIterationStep 𝕀 (function.denote env) sequence output := by
  simp only [schema_eval, ordinalIterationOperator,
    Structure.IsOrdinalIterationStep,
    Structure.IsZeroSuccessorLimitStep,
    Structure.IsOrdinalTotalization,
    Formula.satisfies_disj_iff,
    Formula.satisfies_conj_iff,
    Formula.satisfies_exists_iff,
    Formula.satisfies_neg_iff,
    Formula.satisfies_isZeroLengthSequence_iff 𝕀 hExt,
    Formula.satisfies_isEmpty_iff,
    Formula.satisfies_isSuccessorLengthSequenceWithLast_iff
      𝕀 hExt,
    Formula.satisfies_isOrdinal_iff,
    Formula.satisfies_related_iff,
    Formula.satisfies_isLimitLengthSequenceWithUnion_iff
      𝕀 hExt,
    TermVector.evalEnv_boundParameters_three,
    Definitional.Term.eval_newest]
  rfl

theoremₛ denote_ordinalIteration_iff (𝕀 hExt)
    .. (env function) (α value : ℳ.Domain) :
    (function.ordinalIteration 𝒞).denote env α value ↔
      ℳ.IsOrdinalIteration 𝕀 (function.denote env) α value := by
  have hOperator : (function.ordinalIterationOperator 𝒞).denote env =
        ℳ.IsOrdinalIterationStep 𝕀 (function.denote env) := by
    funext sequence output
    apply propext
    balance [denote_ordinalIterationOperator_iff]
  rw [ordinalIteration]
  rw [Formula.denote_transfiniteRecursion_iff
    𝕀 hExt env (function.ordinalIterationOperator 𝒞) α value]
  rw [hOperator]
  rfl
end BinarySchema
namespace Formula

theoremₛ satisfies_isOrdinalIteration_iff (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {parameterCount depth} (env : Env ℳ depth) (function : BinarySchema parameterCount) (parameters : TermVector parameterCount depth)
    (α value : Term depth) :
    satisfies env (isOrdinalIteration 𝒞 function
          parameters α value) ↔
      ℳ.IsOrdinalIteration 𝕀 (function.denote (parameters.evalEnv env)) (α.eval env) (value.eval env) := by
  rw [isOrdinalIteration, satisfies_related_iff]
  balance [BinarySchema.denote_ordinalIteration_iff]
/-- epsilon 数公式与纸面不动点定义一致。 -/

theoremₛ satisfies_isEpsilonNumber_iff (𝕀 hExt)
    .. (env) (ω α : Term depth) :
    satisfies env (isEpsilonNumber 𝒞 ω α) ↔
      ℳ.IsEpsilonNumber 𝕀 (ω.eval env) (α.eval env) := by
  simp only [isEpsilonNumber, Structure.IsEpsilonNumber,
    satisfies_conj_iff,
    satisfies_isOrdinal_iff,
    satisfies_isOrdinalExponentiation_iff 𝕀 hExt]
/-- 最小 epsilon 数公式与纸面最小性定义一致。 -/

theoremₛ satisfies_isEpsilonZero_iff (𝕀 hExt)
    .. (env) (ω epsilon : Term depth) :
    satisfies env (isEpsilonZero 𝒞 ω epsilon) ↔
      ℳ.IsEpsilonZero 𝕀 (ω.eval env) (epsilon.eval env) := by
  simp only [isEpsilonZero, Structure.IsEpsilonZero,
    satisfies_conj_iff, satisfies_forall_iff,
    satisfies_imp_iff, satisfies_disj_iff, satisfies_mem_iff,
    satisfies_isEpsilonNumber_iff 𝕀 hExt,
    satisfies_extensionalEq_iff_eq hExt,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
end Formula
end Project
end Definitional
namespace ZF
open Definitional.Project
/-- 唯一存在性前提下的两见证相等。 -/
private theorem unique_val_eq {P : ℳ.Domain → Prop}
    (hEx : ∃ value, P value ∧ ∀ other, P other → other = value)
    {first second : ℳ.Domain} (hFirst : P first) (hSecond : P second) :
    first = second := by
  obtain_dep ⟨_, _, hUnique⟩ := hEx
  exact (hUnique first hFirst).trans (hUnique second hSecond).symm
/-- 序数不可能同时互属（避免 `α ∈ β ∈ α` 矛盾）。 -/
private theorem ordinal_not_mem_cycle {α β : ℳ.Domain} (hα : ℳ.IsOrdinal α)
    (hαβ : ℳ.mem α β) (hβα : ℳ.mem β α) : False :=
  have hSelf := hα.transitive β hβα α hαβ
  hα.wellOrder.linear.irrefl α hSelf hSelf
/-- 零阶段处超限迭代的结果必为空集。 -/
private theorem ordinalIteration_zero_elim (hExt : Extensional ℳ) (𝕀 : 𝒞.Interpretation ℳ)
    {function : ℳ.Domain → ℳ.Domain → Prop}
    {zero value : ℳ.Domain} (hZero : ∀ member, ¬ ℳ.mem member zero)
    (hIter : ℳ.IsOrdinalIteration 𝕀 function zero value) :
    ∀ member, ¬ ℳ.mem member value := by
  obtain_dep ⟨sequence, hSequence, hOutput⟩ := hIter
  have hZeroLength : ℳ.IsZeroLengthSequence 𝕀 sequence := ⟨zero, hSequence.1, hZero⟩
  rcases hOutput with hOutput | ⟨_, hSuccessorLength, _⟩ | hOutput
  · exact hOutput.2
  · exact False.elim <| hZeroLength.not_successorLength hExt hSuccessorLength
  · exact False.elim <| hZeroLength.not_limitLength hExt hOutput
/-- 后继阶段处超限迭代的结果必由前驱阶段经全定义化操作得到。 -/
private theorem ordinalIteration_successor_elim (hExt : Extensional ℳ) (𝕀 : 𝒞.Interpretation ℳ)
    {function : ℳ.Domain → ℳ.Domain → Prop}
    {predecessor successor value : ℳ.Domain}
    (hPredecessor : ℳ.IsOrdinal predecessor) (hSuccessor : ℳ.SuccessorOf successor predecessor)
    (hIter : ℳ.IsOrdinalIteration 𝕀 function successor value) :
    ∃ previous,
      ℳ.IsOrdinalIteration 𝕀 function predecessor previous ∧
        ℳ.IsOrdinalTotalization function previous value := by
  obtain_dep ⟨sequence, hSequence, hOutput⟩ := hIter
  have hPredecessorMem : ℳ.mem predecessor successor := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
  obtain_dep ⟨previous, hPreviousPair⟩ := (hSequence.1.2.2 predecessor).mp hPredecessorMem
  have hSuccessorLength : ℳ.IsSuccessorLengthSequenceWithLast 𝕀 sequence previous :=
    ⟨predecessor, hPredecessor, successor, hSuccessor, hSequence.1, hPreviousPair⟩
  have hPreviousIteration := hSequence.recursionValue_of_pairMember hPredecessorMem hPreviousPair
  rcases hOutput with hOutput | ⟨otherPrevious, hOtherLength, hOtherOutput⟩ | hOutput
  · exact False.elim <| hOutput.1.not_successorLength hExt hSuccessorLength
  · have hPreviousEq := hOtherLength.last_eq hExt hSuccessorLength
    subst otherPrevious
    exact ⟨previous, hPreviousIteration, hOtherOutput⟩
  · exact False.elim <| hSuccessorLength.not_limitLength hExt hOutput
/-- 极限阶段处超限迭代步必落在值域之并分支。 -/
private theorem ordinalIteration_limit_elim (hZF : ℳ.Models SetTheory.ZF) (𝕀 : 𝒞.Interpretation ℳ)
    {function : ℳ.Domain → ℳ.Domain → Prop}
    {sequence limit output : ℳ.Domain}
    (hLimit : ℳ.IsLimitOrdinal limit)
    (hSequence : ℳ.IsRecursiveSequence 𝕀 (ℳ.IsOrdinalIterationStep 𝕀 function) sequence limit)
    (hOutput : ℳ.IsOrdinalIterationStep 𝕀 function sequence output) :
    ℳ.IsLimitLengthSequenceWithUnion 𝕀 sequence output := by
  obtain_dep ⟨_, hCanonical⟩ := exists_limitLengthSequenceWithUnion hZF 𝕀 hSequence.1 hLimit
  rcases hOutput with hOutput | ⟨_, hSuccessorLength, _⟩ | hOutput
  · exact False.elim <| hOutput.1.not_limitLength hZF.1 hCanonical
  · exact False.elim <| hSuccessorLength.not_limitLength hZF.1 hCanonical
  · exact hOutput
/-- 序数类函数在域外补空集后，对所有对象全定义且单值。 -/
theoremₛ ordinalTotalization_isClassFunction (hZF : ℳ.Models SetTheory.ZF)
    {function} (hFunction : ℳ.IsClassFunctionOnOrdinals function) :
    ∀ input,
      ∃ output,
        ℳ.IsOrdinalTotalization function input output ∧
          ∀ other,
            ℳ.IsOrdinalTotalization function input other →
              other = output := by
  intro input
  by_cases hInput : ℳ.IsOrdinal input
  · obtain_dep ⟨output, hOutput, hUnique⟩ := hFunction input hInput
    refine_pack ⟨output, Or.inl ⟨hInput, hOutput⟩, fun other hOther => ?_⟩
    rcases hOther with hOther | hOther
    · balance [hUnique, hOther.2]
    · exact False.elim (hOther.1 hInput)
  · letₛ output := ⟪∅[ℳ]⟫ with hOutput
    refine_pack ⟨output, Or.inr ⟨hInput, hOutput⟩, fun other hOther => ?_⟩
    rcases hOther with hOther | hOther
    · exact False.elim (hInput hOther.1)
    · balance [hZF.1.eq_of_empty_l hOther.2]
/-- 从零序数开始的迭代步在所有超限序列上全定义且单值。 -/
theoremₛ ordinalIterationStep_isClassFunctionOnTransfiniteSequences (hZF) (𝕀 : 𝒞.Interpretation ℳ)
    .. (hFunction) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 (ℳ.IsOrdinalIterationStep 𝕀 function) := by
  letₛ zero := ⟪∅[ℳ]⟫ with hZero
  exact
    zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences
      hZF 𝕀 (fun initial => ∀ value, ¬ ℳ.mem value initial) (ℳ.IsOrdinalTotalization function)
      ⟨zero, hZero, fun _ hOther =>
        hZF.1.eq_of_empty_l hOther hZero⟩ (ordinalTotalization_isClassFunction hZF hFunction)
/-- 迭代算子的 schema 解释在所有超限序列上全定义且单值。 -/
theoremₛ ordinalIterationOperator_isClassFunctionOnTransfiniteSequences (hZF 𝕀)
    {parameterCount} (env : Env ℳ parameterCount) (function : Definitional.Project.BinarySchema parameterCount) (hFunction :
      ℳ.IsClassFunctionOnOrdinals (function.denote env)) :
    ℳ.IsClassFunctionOnTransfiniteSequences 𝕀 ((function.ordinalIterationOperator 𝒞).denote env) := by
  have hStep :=
    ordinalIterationStep_isClassFunctionOnTransfiniteSequences
      hZF 𝕀 hFunction
  intro sequence hSequence
  obtain_dep ⟨output, hOutput, hUnique⟩ := hStep sequence hSequence
  refine ⟨output, ?_, fun other hOther => hUnique other ?_⟩
  · balance [Iff.mpr, BinarySchema.denote_ordinalIterationOperator_iff, hZF.1]
  · balance [Iff.mp, BinarySchema.denote_ordinalIterationOperator_iff, hZF.1]
/-- 从零序数开始的迭代关系在序数类上全定义且单值。 -/
theoremₛ ordinalIteration_isClassFunctionOnOrdinals (hZF 𝕀)
    {parameterCount} (env function hFunction) :
    ℳ.IsClassFunctionOnOrdinals ((function.ordinalIteration 𝒞).denote env) := by
  simpa [BinarySchema.ordinalIteration] using
    transfiniteRecursion_isClassFunctionOnOrdinals
      hZF 𝕀 env (function.ordinalIterationOperator 𝒞)
      (ordinalIterationOperator_isClassFunctionOnTransfiniteSequences hZF 𝕀 env function hFunction)
/-- 从零序数开始的迭代关系在每个序数处存在唯一值。 -/
theoremₛ ordinalIteration_existsUnique (hZF 𝕀)
    {parameterCount} (env function hFunction)
    {α} (hα : ℳ.IsOrdinal α) :
    ∃ value,
      ℳ.IsOrdinalIteration 𝕀 (function.denote env) α value ∧
        ∀ other,
          ℳ.IsOrdinalIteration 𝕀 (function.denote env) α other →
            other = value := by
  obtain_dep ⟨value, hValue, hUnique⟩ :=
    ordinalIteration_isClassFunctionOnOrdinals hZF 𝕀 env function hFunction α hα
  refine ⟨value, ?_, fun other hOther => hUnique other ?_⟩
  · balance [Iff.mp, BinarySchema.denote_ordinalIteration_iff, hZF.1]
  · balance [Iff.mpr, BinarySchema.denote_ordinalIteration_iff, hZF.1]
/-- 序数值类函数从零序数开始的每个迭代值仍是序数。 -/
theoremₛ ordinalIteration_isOrdinalClassFunction (hZF 𝕀)
    .. (env function) (hOrdinal :
      ℳ.IsOrdinalClassFunction (function.denote env)) :
    ℳ.IsOrdinalClassFunction ((function.ordinalIteration 𝒞).denote env) := by
  have hClass := ordinalIteration_isClassFunctionOnOrdinals hZF 𝕀 env function hOrdinal.1
  have hDenote := BinarySchema.denote_ordinalIteration_iff 𝕀 hZF.1 env function
  refine_balance [ordinalClassFunction_of_progressive]
  intro α hα hPrevious value hValue
  have hIteration := (hDenote α value).mp hValue
  -- 递归算子的三支与当前序数的零、后继、极限分类逐一对应。
  rcases hα.classify hZF.1 with hZero | hSuccessor | hLimit
  · exact Structure.IsOrdinal.of_no_members
      (ordinalIteration_zero_elim hZF.1 𝕀 hZero hIteration)
  · obtain_dep ⟨predecessor, hPredecessorOrdinal, hSuccessor⟩ := hSuccessor
    obtain_dep ⟨previous, hPreviousIter, hTotal⟩ :=
      ordinalIteration_successor_elim hZF.1 𝕀 hPredecessorOrdinal hSuccessor hIteration
    have hPredecessorMem : ℳ.mem predecessor α := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
    have hPreviousOrdinal := hPrevious predecessor hPredecessorMem previous ((hDenote predecessor previous).mpr hPreviousIter)
    rcases hTotal with hFunctionValue | hOutside
    · balance [hOrdinal.2, hFunctionValue.2]
    · exact False.elim (hOutside.1 hPreviousOrdinal)
  · obtain_dep ⟨sequence, hSequence, hOutput⟩ := hIteration
    obtain_dep ⟨_, _, _, range, hRange, hUnion⟩ :=
      ordinalIteration_limit_elim hZF 𝕀 hLimit hSequence hOutput
    refine_balance [Structure.IsOrdinal.of_union, ZF.modelsKP]
    intro member hMember
    obtain_dep ⟨index, hMemberPair⟩ := (hRange member).mp hMember
    have hIndex : ℳ.mem index α := (hSequence.1.2.2 index).mpr ⟨member, hMemberPair⟩
    exact hPrevious index hIndex member <|
      (hDenote index member).mpr (hSequence.recursionValue_of_pairMember hIndex hMemberPair)
/-- 序数值类函数的每个序数阶段迭代值都是序数。 -/
theoremₛ ordinalIteration_isOrdinal (hZF 𝕀)
    .. (env function hOrdinal)
    {α value} (hα) (hValue :
      ℳ.IsOrdinalIteration 𝕀 (function.denote env) α value) :
    ℳ.IsOrdinal value :=
  (ordinalIteration_isOrdinalClassFunction hZF 𝕀 env function hOrdinal).2
    α value hα <| (BinarySchema.denote_ordinalIteration_iff 𝕀 hZF.1 env function α value).mpr hValue
/-- 迭代的零步方程：零阶段仍取零序数。 -/
theoremₛ ordinalIteration_zero_iff (hZF 𝕀)
    {parameterCount} (env function hFunction)
    {zero value} (hZero : ∀ member, ¬ ℳ.mem member zero) :
    ℳ.IsOrdinalIteration 𝕀 (function.denote env) zero value ↔
      ∀ member, ¬ ℳ.mem member value := by
  constructor
  · exact ordinalIteration_zero_elim hZF.1 𝕀 hZero
  · intro hValue
    obtain_dep ⟨selected, hSelected, _⟩ :=
      ordinalIteration_existsUnique hZF 𝕀 env function hFunction (Structure.IsOrdinal.of_no_members hZero)
    have hSelectedEmpty := ordinalIteration_zero_elim hZF.1 𝕀 hZero hSelected
    have hSelectedEq := hZF.1.eq_of_empty_l hSelectedEmpty hValue
    simpa [hSelectedEq] using hSelected
/-- 迭代的后继步方程：下一阶段应用一次原序数值函数。 -/
theoremₛ ordinalIteration_successor_iff (hZF 𝕀)
    .. (env function hOrdinal)
    {predecessor successor value} (hPredecessor : ℳ.IsOrdinal predecessor) (hSuccessor : ℳ.SuccessorOf successor predecessor) :
    ℳ.IsOrdinalIteration 𝕀 (function.denote env) successor value ↔
      ∃ previous,
        ℳ.IsOrdinalIteration 𝕀 (function.denote env) predecessor previous ∧
          function.denote env previous value := by
  have successorIterationData {selected : ℳ.Domain}
      (hSelected : ℳ.IsOrdinalIteration 𝕀 (function.denote env) successor selected) :
      ∃ previous,
        ℳ.IsOrdinalIteration 𝕀 (function.denote env) predecessor previous ∧
          function.denote env previous selected := by
    obtain_dep ⟨previous, hPrevious, hTotal⟩ :=
      ordinalIteration_successor_elim hZF.1 𝕀 hPredecessor hSuccessor hSelected
    have hPreviousOrdinal := ordinalIteration_isOrdinal hZF 𝕀 env function hOrdinal hPredecessor hPrevious
    rcases hTotal with hFunctionValue | hOutside
    · exact ⟨previous, hPrevious, hFunctionValue.2⟩
    · exact False.elim (hOutside.1 hPreviousOrdinal)
  constructor
  · exact successorIterationData
  · rintro ⟨previous, hPrevious, hValue⟩
    have hSuccessorOrdinal := KP.successor_isOrdinal (ZF.modelsKP hZF) hPredecessor hSuccessor
    obtain_dep ⟨selected, hSelected, _⟩ :=
      ordinalIteration_existsUnique hZF 𝕀 env function hOrdinal.1 hSuccessorOrdinal
    obtain_dep ⟨selectedPrevious, hSelectedPrevious, hSelectedValue⟩ := successorIterationData hSelected
    have hPreviousEq := unique_val_eq
      (ordinalIteration_existsUnique hZF 𝕀 env function hOrdinal.1 hPredecessor)
      hSelectedPrevious hPrevious
    subst selectedPrevious
    have hPreviousOrdinal := ordinalIteration_isOrdinal hZF 𝕀 env function hOrdinal hPredecessor hPrevious
    have hSelectedEq := unique_val_eq (hOrdinal.1 previous hPreviousOrdinal) hSelectedValue hValue
    simpa [hSelectedEq] using hSelected
/-- 迭代的极限步方程：极限阶段取此前迭代值集合的并。 -/
theoremₛ ordinalIteration_limit_iff (hZF 𝕀)
    {parameterCount} (env function hFunction)
    {limit value} (hLimit : ℳ.IsLimitOrdinal limit) :
    ℳ.IsOrdinalIteration 𝕀 (function.denote env) limit value ↔
      ∃ range, (∀ member,
          ℳ.mem member range ↔
            ∃ index, ℳ.mem index limit ∧
              ℳ.IsOrdinalIteration 𝕀 (function.denote env) index member) ∧
          ℳ.IsUnionOf value range := by
  have limitIterationData {selected : ℳ.Domain}
      (hSelected : ℳ.IsOrdinalIteration 𝕀 (function.denote env) limit selected) :
      ∃ range, (∀ member,
          ℳ.mem member range ↔
            ∃ index, ℳ.mem index limit ∧
              ℳ.IsOrdinalIteration 𝕀 (function.denote env) index member) ∧
          ℳ.IsUnionOf selected range := by
    apply Structure.IsRecursionValue.limit_range hSelected
    · intro sequence output hSequence hOutput
      exact ordinalIteration_limit_elim hZF 𝕀 hLimit hSequence hOutput
    · intro index hIndex first second hFirst hSecond
      exact unique_val_eq
        (ordinalIteration_existsUnique hZF 𝕀 env function hFunction (hLimit.1.mem hIndex))
        hFirst hSecond
  constructor
  · exact limitIterationData
  · rintro ⟨range, hRange, hUnion⟩
    obtain_dep ⟨selected, hSelected, _⟩ :=
      ordinalIteration_existsUnique hZF 𝕀 env function hFunction hLimit.1
    obtain_dep ⟨selectedRange, hSelectedRange, hSelectedUnion⟩ := limitIterationData hSelected
    have hRangeEq : range = selectedRange := by balance [hZF.1.eq_of_spec_l]
    subst selectedRange
    have hValueEq : value = selected := by balance [Structure.IsUnionOf.eq, hZF.1]
    simpa [hValueEq] using hSelected
/--
若零序数严格小于它的首个函数值，则从零序数开始的迭代在 `ω` 上严格递增。
-/
theoremₛ ordinalIteration_isIncreasing_on_omega (hZF 𝕀)
    .. (env function) (hNormal :
      ℳ.IsNormalOrdinalFunction (function.denote env))
    {ω} (hω : ℳ.IsOmega ω) (hInitialGrowth : ∀ zero, (∀ member, ¬ ℳ.mem member zero) →
        ∀ next, function.denote env zero next →
          ℳ.mem zero next) :
    ∀ α, ℳ.mem α ω →
      ∀ predecessor, ℳ.mem predecessor α →
        ∀ predecessorValue αValue,
          ℳ.IsOrdinalIteration 𝕀 (function.denote env) predecessor predecessorValue →
            ℳ.IsOrdinalIteration 𝕀 (function.denote env) α αValue →
            ℳ.mem predecessorValue αValue := by
  let iteration := function.ordinalIteration 𝒞
  have hDenote := BinarySchema.denote_ordinalIteration_iff 𝕀 hZF.1 env function
  let property : ℳ.Domain → Prop := fun α =>
    ∀ predecessor, ℳ.mem predecessor α →
      ∀ predecessorValue αValue,
        iteration.denote env predecessor predecessorValue →
        iteration.denote env α αValue →
          ℳ.mem predecessorValue αValue
  have hProperty : ∀ α, ℳ.mem α ω → property α := by
    apply hω.induction property
    · have read := Formula.satisfies_ordinalIncreasingAt_iff env iteration
      letₛ D := ⟪x ∈ ω | read(x)⟫ with hD
      exact ⟨D, hD⟩
    · intro empty hEmpty predecessor hPredecessor
      exact False.elim (hEmpty predecessor hPredecessor)
    · intro predecessor hPredecessorOmega hPredecessorProperty
        successor hSuccessor earlier hEarlier predecessorValue successorValue
        hEarlierValue hSuccessorValue
      have hPredecessorOrdinal := hω.members_areOrdinals (ZF.modelsKP hZF) predecessor hPredecessorOmega
      have hSuccessorOrdinal := KP.successor_isOrdinal (ZF.modelsKP hZF) hPredecessorOrdinal hSuccessor
      have hSuccessorIteration := (hDenote successor successorValue).mp hSuccessorValue
      obtain_dep ⟨previousValue, hPreviousIteration, hSuccessorFunction⟩ :=
        (ordinalIteration_successor_iff hZF 𝕀 env function hNormal.1 hPredecessorOrdinal hSuccessor).mp
          hSuccessorIteration
      have hPreviousValue := (hDenote predecessor previousValue).mpr hPreviousIteration
      have hPreviousOrdinal := ordinalIteration_isOrdinal hZF 𝕀 env function hNormal.1 hPredecessorOrdinal hPreviousIteration
      have hSuccessorValueOrdinal := ordinalIteration_isOrdinal hZF 𝕀 env function hNormal.1 hSuccessorOrdinal hSuccessorIteration
      have hPreviousSuccessor : ℳ.mem previousValue successorValue := by
        by_cases hPredecessorNonempty : ∃ member, ℳ.mem member predecessor
        · obtain_dep ⟨prior, hPriorOmega, hPredecessorSuccessor⟩ :=
            hω.exists_predecessor_of_mem_of_nonempty hZF hPredecessorOmega hPredecessorNonempty
          obtain_dep ⟨priorValue, hPriorIteration, hPreviousFunction⟩ :=
            (ordinalIteration_successor_iff hZF 𝕀 env function hNormal.1
              (hω.members_areOrdinals (ZF.modelsKP hZF) prior hPriorOmega)
              hPredecessorSuccessor).mp hPreviousIteration
          have hPriorValue := (hDenote prior priorValue).mpr hPriorIteration
          have hPriorPredecessor : ℳ.mem prior predecessor := (hPredecessorSuccessor prior).mpr (Or.inr fun _ => Iff.rfl)
          have hPriorValuePredecessor :=
            hPredecessorProperty prior hPriorPredecessor priorValue previousValue hPriorValue hPreviousValue
          balance [hNormal.2.1, ordinalIteration_isOrdinal, hNormal.1, hω.members_areOrdinals, ZF.modelsKP]
        · have hPredecessorEmpty : ∀ member, ¬ ℳ.mem member predecessor :=
            fun member hMember => hPredecessorNonempty ⟨member, hMember⟩
          balance [hInitialGrowth, Iff.mp, ordinalIteration_zero_iff, hNormal.1.1]
      rcases (hSuccessor earlier).mp hEarlier with hEarlierPredecessor | hSame
      · have hEarlierPrevious :=
          hPredecessorProperty earlier hEarlierPredecessor predecessorValue previousValue hEarlierValue hPreviousValue
        balance [hSuccessorValueOrdinal.transitive]
      · have hEarlierEq := hZF.1.eq_of_same_members earlier predecessor hSame
        subst earlier
        have hValueEq := unique_val_eq
          (ordinalIteration_existsUnique hZF 𝕀 env function hNormal.1.1 hPredecessorOrdinal)
          ((hDenote predecessor predecessorValue).mp hEarlierValue) hPreviousIteration
        simpa [hValueEq] using hPreviousSuccessor
  intro α hα predecessor hPredecessor predecessorValue αValue hPredecessorValue hαValue
  exact hProperty α hα predecessor hPredecessor predecessorValue αValue
    ((hDenote predecessor predecessorValue).mpr hPredecessorValue)
    ((hDenote α αValue).mpr hαValue)
/--
任意满足 `0 < F(0)` 的可定义正规序数函数都有一个非零极限不动点。
证明取从零开始的 `ω` 次迭代之上确界，并用正规函数的连续性把函数作用与该上确界
交换。
-/
theoremₛ normalFunction_exists_limitFixedPoint (hZF 𝕀)
    .. (env function hNormal) (hω hInitialGrowth) :
    ∃ fixed,
      ℳ.IsOrdinalIteration 𝕀 (function.denote env) ω fixed ∧
        ℳ.IsLimitOrdinal fixed ∧
          function.denote env fixed fixed := by
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  have hωLimit := hω.isLimitOrdinal (ZF.modelsKP hZF)
  have hIncreasing := ordinalIteration_isIncreasing_on_omega hZF 𝕀 env function hNormal hω hInitialGrowth
  obtain_dep ⟨fixed, hFixedIteration, _⟩ :=
    ordinalIteration_existsUnique hZF 𝕀 env function hNormal.1.1 hωOrdinal
  have hFixedOrdinal := ordinalIteration_isOrdinal hZF 𝕀 env function hNormal.1 hωOrdinal hFixedIteration
  obtain_dep ⟨range, hRange, hUnion⟩ :=
    (ordinalIteration_limit_iff hZF 𝕀 env function hNormal.1.1 hωLimit).mp hFixedIteration
  -- 收敛 `fixed` 成员的拆包与入集包装，避免四处重复展开 `(hUnion _)` / `(hRange _)`。
  have mem_fixed_of_mem_iter {idx val elem : ℳ.Domain}
      (hIdx : ℳ.mem idx ω) (hVal : ℳ.IsOrdinalIteration 𝕀 (function.denote env) idx val)
      (hElem : ℳ.mem elem val) : ℳ.mem elem fixed :=
    (hUnion elem).mpr ⟨val, (hRange val).mpr ⟨idx, hIdx, hVal⟩, hElem⟩
  have unwrap_mem_fixed {elem : ℳ.Domain} (hElem : ℳ.mem elem fixed) :
      ∃ index current, ℳ.mem index ω ∧
        ℳ.IsOrdinalIteration 𝕀 (function.denote env) index current ∧ ℳ.mem elem current := by
    obtain_dep ⟨current, hCurrentRange, hElemCurrent⟩ := (hUnion elem).mp hElem
    obtain_dep ⟨index, hIndex, hCurrent⟩ := (hRange current).mp hCurrentRange
    exact ⟨index, current, hIndex, hCurrent, hElemCurrent⟩
  -- 每个有限阶段都能推进到下一阶段，并由严格递增性得到当前值属于下一值。
  have exists_nextIterationValue
      {index current : ℳ.Domain} (hIndex : ℳ.mem index ω)
      (hCurrent : ℳ.IsOrdinalIteration 𝕀 (function.denote env) index current) :
      ∃ successor next,
        ℳ.mem successor ω ∧
          ℳ.SuccessorOf successor index ∧
          ℳ.IsOrdinalIteration 𝕀 (function.denote env) successor next ∧
          function.denote env current next ∧
          ℳ.mem current next := by
    obtain_dep ⟨successor, hSuccessor, hSuccessorOmega⟩ := hω.1.2 index hIndex
    have hIndexOrdinal := hω.members_areOrdinals (ZF.modelsKP hZF) index hIndex
    have hSuccessorOrdinal := KP.successor_isOrdinal (ZF.modelsKP hZF) hIndexOrdinal hSuccessor
    obtain_dep ⟨next, hNext, _⟩ :=
      ordinalIteration_existsUnique hZF 𝕀 env function hNormal.1.1 hSuccessorOrdinal
    obtain_dep ⟨previous, hPrevious, hFunction⟩ :=
      (ordinalIteration_successor_iff hZF 𝕀 env function hNormal.1 hIndexOrdinal hSuccessor).mp hNext
    have hPreviousEq := unique_val_eq
      (ordinalIteration_existsUnique hZF 𝕀 env function hNormal.1.1 hIndexOrdinal) hPrevious hCurrent
    subst previous
    have hIndexSuccessor : ℳ.mem index successor := (hSuccessor index).mpr (Or.inr fun _ => Iff.rfl)
    exact_pack ⟨successor, next, hSuccessorOmega, hSuccessor, hNext, hFunction, by balance [hIncreasing]⟩
  -- `ω` 阶段的值非空且传递，因此确为极限序数。
  have hFixedLimit : ℳ.IsLimitOrdinal fixed := by
    refine ⟨hFixedOrdinal, ?_, ?_⟩
    · obtain_dep ⟨zero, hZero, hZeroOmega⟩ := hω.1.1
      obtain_dep ⟨zeroValue, hZeroValue, _⟩ :=
        ordinalIteration_existsUnique hZF 𝕀 env function hNormal.1.1 (Structure.IsOrdinal.of_no_members hZero)
      obtain_dep ⟨successor, next, hSuccessorOmega, _, hNext, _, hZeroNext⟩ :=
        exists_nextIterationValue hZeroOmega hZeroValue
      exact ⟨zeroValue, mem_fixed_of_mem_iter hSuccessorOmega hNext hZeroNext⟩
    · intro member hMember
      obtain_dep ⟨index, current, hIndex, hCurrent, hMemberCurrent⟩ := unwrap_mem_fixed hMember
      obtain_dep ⟨successor, next, hSuccessorOmega, _, hNext, _, hCurrentNext⟩ :=
        exists_nextIterationValue hIndex hCurrent
      exact ⟨current, mem_fixed_of_mem_iter hSuccessorOmega hNext hCurrentNext, hMemberCurrent⟩
  obtain_dep ⟨image, hImage, _⟩ := hNormal.1.1 fixed hFixedOrdinal
  obtain_dep ⟨imageRange, hImageRange, hImageUnion⟩ := hNormal.2.2 fixed image ⟨hFixedLimit, hImage⟩
  -- 连续性把 `F(fixed)` 化为此前函数值的并；两边逐成员比较即可识别为同一序数。
  have hImageEq : image = fixed := by
    apply hZF.1.eq_of_same_members
    intro member
    constructor
    · intro hMember
      obtain_dep ⟨functionValue, hFunctionValueRange, hMemberFunctionValue⟩ := (hImageUnion member).mp hMember
      obtain_dep ⟨input, hInputFixed, hInputFunction⟩ := (hImageRange functionValue).mp hFunctionValueRange
      obtain_dep ⟨index, current, hIndex, hCurrent, hInputCurrent⟩ := unwrap_mem_fixed hInputFixed
      obtain_dep ⟨successor, next, hSuccessorOmega, _, hNext, hCurrentFunction, _⟩ :=
        exists_nextIterationValue hIndex hCurrent
      have hFunctionValueNext : ℳ.mem functionValue next :=
        hNormal.2.1 input current (hFixedOrdinal.mem hInputFixed)
          (ordinalIteration_isOrdinal hZF 𝕀 env function hNormal.1
            (hω.members_areOrdinals (ZF.modelsKP hZF) index hIndex) hCurrent)
          hInputCurrent functionValue next hInputFunction hCurrentFunction
      have hNextOrdinal := ordinalIteration_isOrdinal hZF 𝕀 env function hNormal.1
        (hω.members_areOrdinals (ZF.modelsKP hZF) successor hSuccessorOmega) hNext
      exact mem_fixed_of_mem_iter hSuccessorOmega hNext
        (hNextOrdinal.transitive functionValue hFunctionValueNext member hMemberFunctionValue)
    · intro hMember
      obtain_dep ⟨index, current, hIndex, hCurrent, hMemberCurrent⟩ := unwrap_mem_fixed hMember
      obtain_dep ⟨successor, next, hSuccessorOmega, _, hNext, hCurrentFunction, hCurrentNext⟩ :=
        exists_nextIterationValue hIndex hCurrent
      have hCurrentFixed := mem_fixed_of_mem_iter hSuccessorOmega hNext hCurrentNext
      have hNextRange : ℳ.mem next imageRange := (hImageRange next).mpr ⟨current, hCurrentFixed, hCurrentFunction⟩
      have hNextOrdinal := ordinalIteration_isOrdinal hZF 𝕀 env function hNormal.1
        (hω.members_areOrdinals (ZF.modelsKP hZF) successor hSuccessorOmega) hNext
      exact (hImageUnion member).mpr ⟨next, hNextRange, by balance [hNextOrdinal.transitive]⟩
  exact ⟨fixed, hFixedIteration, hFixedLimit, by simpa [hImageEq] using hImage⟩
/-!
## `epsilon_0`
-/
/-- ZF 中存在一个以 `ω` 为底的序数幂不动点。 -/
theoremₛ exists_epsilonNumber (hZF 𝕀)
    .. (hω) :
    ∃ epsilon,
      ℳ.IsEpsilonNumber 𝕀 ω epsilon := by
  obtain_dep ⟨one, hOne, hOneOmega⟩ := hω.exists_ordinalOne_mem
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  let env : Env ℳ 1 := {
    bound := fun _ => ω
    free := fun _ => Classical.choice ℳ.nonempty
  }
  have hNormal :
      ℳ.IsNormalOrdinalFunction ((BinarySchema.ordinalExponentiation 𝒞).denote env) := by
    have hRelation : (BinarySchema.ordinalExponentiation 𝒞).denote env =
          fun exponent power => ℳ.IsOrdinalExponentiation 𝕀 power ω exponent := by
      funext exponent power
      apply propext
      simpa [env] using BinarySchema.denote_ordinalExponentiation_iff 𝕀 hZF.1 env exponent power
    rw [hRelation]
    balance [ordinalExponentiation_isNormalOrdinalFunction]
  have hInitialGrowth :
      ∀ zero, (∀ member, ¬ ℳ.mem member zero) →
        ∀ next, (BinarySchema.ordinalExponentiation 𝒞).denote env zero next →
          ℳ.mem zero next := by
    intro zero hZero next hNext
    have hNextSemantic := (BinarySchema.denote_ordinalExponentiation_iff 𝕀 hZF.1 env zero next).mp hNext
    obtain_dep ⟨oneZero, hOneZero, hNextSuccessor⟩ :=
      (ordinalExponentiation_zero_iff hZF 𝕀 hωOrdinal hZero).mp hNextSemantic
    have hOneZeroEq : oneZero = zero := by balance [hZF.1.eq_of_empty_l]
    subst oneZero
    exact (hNextSuccessor zero).mpr (Or.inr fun _ => Iff.rfl)
  obtain_dep ⟨epsilon, hIteration, _, hFixed⟩ :=
    normalFunction_exists_limitFixedPoint hZF 𝕀 env (BinarySchema.ordinalExponentiation 𝒞) hNormal hω hInitialGrowth
  have hFixedExponentiation := (BinarySchema.denote_ordinalExponentiation_iff 𝕀 hZF.1 env epsilon epsilon).mp hFixed
  have hEpsilonOrdinal := ordinalIteration_isOrdinal hZF 𝕀 env (BinarySchema.ordinalExponentiation 𝒞)
    hNormal.1 hωOrdinal hIteration
  exact ⟨epsilon, hEpsilonOrdinal, hFixedExponentiation⟩
/-- ZF 中存在最小的以 `ω` 为底的序数幂不动点。 -/
theoremₛ epsilonZero_exists (hZF 𝕀)
    .. (hω) :
    ∃ epsilon,
      ℳ.IsEpsilonZero 𝕀 ω epsilon := by
  obtain_dep ⟨upper, hUpper⟩ := exists_epsilonNumber hZF 𝕀 hω
  letₛ bound := ⟪succₛ(upper)⟫ with hBound
  have hBoundOrdinal := KP.successor_isOrdinal (ZF.modelsKP hZF) hUpper.1 hBound
  letₛ candidates := ⟪value ∈ bound |
    Formula.satisfies_isEpsilonNumber_iff(ω, value)⟫ using 𝕀 with hCandidatesSemantic
  -- 在已知 epsilon 数的后继中分离全部 epsilon 数，再取该序数良序下的最小元。
  have hCandidatesSubset : ℳ.MemberSubset candidates bound :=
    fun value hValue => ((hCandidatesSemantic value).mp hValue).1
  have hCandidatesNonempty : ∃ value, ℳ.mem value candidates :=
    ⟨upper, (hCandidatesSemantic upper).mpr ⟨(hBound upper).mpr (Or.inr fun _ => Iff.rfl), hUpper⟩⟩
  obtain_dep ⟨epsilon, hEpsilonCandidates, hLeast⟩ :=
    hBoundOrdinal.least_eq_l hZF.1 hCandidatesSubset hCandidatesNonempty
  have hEpsilonData := (hCandidatesSemantic epsilon).mp hEpsilonCandidates
  refine ⟨epsilon, hEpsilonData.2, fun candidate hCandidate => ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hEpsilonData.2.1 hCandidate.1 with
    hEpsilonEq | hEpsilonCandidate | hCandidateEpsilon
  · exact Or.inl hEpsilonEq
  · exact Or.inr hEpsilonCandidate
  · have hCandidateBound : ℳ.mem candidate bound := by
      balance [hBoundOrdinal.transitive, hEpsilonData.1]
    have hCandidateCandidates := (hCandidatesSemantic candidate).mpr ⟨hCandidateBound, hCandidate⟩
    rcases hLeast candidate hCandidateCandidates with hLeastEq | hEpsilonCandidate
    · subst candidate
      exact False.elim <| hEpsilonData.2.1.wellOrder.linear.irrefl epsilon hCandidateEpsilon hCandidateEpsilon
    · exact False.elim <| ordinal_not_mem_cycle hEpsilonData.2.1 hEpsilonCandidate hCandidateEpsilon
/-- 给定 `ω` 后，最小 epsilon 数唯一。 -/
theoremₛ epsilonZero_unique (𝕀)
    {ω first second} (hFirst : ℳ.IsEpsilonZero 𝕀 ω first) (hSecond : ℳ.IsEpsilonZero 𝕀 ω second) :
    first = second := by
  rcases hFirst.2 second hSecond.1 with hEq | hFirstSecond
  · exact hEq
  · rcases hSecond.2 first hFirst.1 with hEq | hSecondFirst
    · exact hEq.symm
    · exact False.elim <| ordinal_not_mem_cycle hFirst.1.1 hFirstSecond hSecondFirst
/-- 给定 `ω` 后，最小 epsilon 数存在且唯一。 -/
theoremₛ epsilonZero_existsUnique (hZF 𝕀)
    .. (hω) :
    ∃ epsilon,
      ℳ.IsEpsilonZero 𝕀 ω epsilon ∧
        ∀ other,
          ℳ.IsEpsilonZero 𝕀 ω other →
            other = epsilon := by
  obtain_dep ⟨epsilon, hEpsilon⟩ := epsilonZero_exists hZF 𝕀 hω
  exact ⟨epsilon, hEpsilon, fun other hOther => epsilonZero_unique 𝕀 hOther hEpsilon⟩
end ZF
end SetTheory
end YesMetaZFC
