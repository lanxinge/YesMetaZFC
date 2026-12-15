import YesMetaZFC.SetTheory.Ord.Recursion
/-!
# 序数序列极限与正规函数
本文件形式化定义 2.17：不下降序数序列的极限，以及严格递增且在极限处连续的正规
序列和正规类函数。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- `sequence` 是长度为 `length` 的序数值序列。 -/
noncomputable def IsOrdinalValuedSequence {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sequence length : ℳ.Domain) : Prop :=
  ℳ.IsSequenceOfLength 𝕀 sequence length ∧
    ∀ index, ℳ.mem index length →
      ∀ value, ℳ.PairMember 𝕀 index value sequence →
        ℳ.IsOrdinal value
/-- `sequence` 是不下降序数序列。 -/
noncomputable def IsNondecreasingOrdinalSequence {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sequence length : ℳ.Domain) : Prop :=
  ℳ.IsOrdinalValuedSequence 𝕀 sequence length ∧
    ∀ left, ℳ.mem left length →
      ∀ right, ℳ.mem right length → ℳ.mem left right →
        ∀ leftValue rightValue,
          ℳ.PairMember 𝕀 left leftValue sequence →
          ℳ.PairMember 𝕀 right rightValue sequence →
            leftValue = rightValue ∨ ℳ.mem leftValue rightValue
/-- `sequence` 是严格递增序数序列。 -/
noncomputable def IsIncreasingOrdinalSequence {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sequence length : ℳ.Domain) : Prop :=
  ℳ.IsOrdinalValuedSequence 𝕀 sequence length ∧
    ∀ left, ℳ.mem left length →
      ∀ right, ℳ.mem right length → ℳ.mem left right →
        ∀ leftValue rightValue,
          ℳ.PairMember 𝕀 left leftValue sequence →
          ℳ.PairMember 𝕀 right rightValue sequence →
            ℳ.mem leftValue rightValue
/-- `limit` 是序数值序列全部值的上确界。 -/
noncomputable def IsOrdinalSequenceLimit {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (limit sequence length : ℳ.Domain) : Prop :=
  ℳ.IsOrdinal limit ∧
    ℳ.IsOrdinalValuedSequence 𝕀 sequence length ∧
      ∃ range,
        ℳ.IsRangeOf 𝕀 range sequence ∧
          ℳ.IsUnionOf limit range
/-- `limit` 是不下降序数序列的极限。 -/
noncomputable def IsLimitOfNondecreasingOrdinalSequence {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (limit sequence length : ℳ.Domain) : Prop :=
  ℳ.IsNondecreasingOrdinalSequence 𝕀 sequence length ∧
    ℳ.IsOrdinalSequenceLimit 𝕀 limit sequence length
/-- 序列在定义域内的每个非零极限位置都等于此前值域的并。 -/
noncomputable def IsContinuousOrdinalSequence {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sequence length : ℳ.Domain) : Prop :=
  ℳ.IsOrdinalValuedSequence 𝕀 sequence length ∧
    ∀ index, ℳ.mem index length →
      ∀ value,
        ℳ.IsLimitOrdinal index ∧
          ℳ.PairMember 𝕀 index value sequence →
        ∃ restriction range,
          ℳ.IsRestrictionOf 𝕀 restriction sequence index ∧
            ℳ.IsRangeOf 𝕀 range restriction ∧
              ℳ.IsUnionOf value range
/-- `sequence` 是严格递增且连续的序数序列。 -/
noncomputable def IsNormalOrdinalSequence {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (sequence length : ℳ.Domain) : Prop :=
  ℳ.IsIncreasingOrdinalSequence 𝕀 sequence length ∧
    ℳ.IsContinuousOrdinalSequence 𝕀 sequence length
/-- `function` 是序数类上的全定义、单值且序数值类函数。 -/
noncomputable def IsOrdinalClassFunction (ℳ : Structure.{u}) (function : ℳ.Domain → ℳ.Domain → Prop) : Prop :=
  ℳ.IsClassFunctionOnOrdinals function ∧
    ∀ α value,
      ℳ.IsOrdinal α → function α value →
        ℳ.IsOrdinal value
/-- `function` 在序数类上严格递增。 -/
noncomputable def IsIncreasingOnOrdinals (ℳ : Structure.{u}) (function : ℳ.Domain → ℳ.Domain → Prop) : Prop :=
  ∀ left right,
    ℳ.IsOrdinal left → ℳ.IsOrdinal right → ℳ.mem left right →
      ∀ leftValue rightValue,
        function left leftValue → function right rightValue →
          ℳ.mem leftValue rightValue
/-- `function` 在每个非零极限序数处等于此前值集合的并。 -/
noncomputable def IsContinuousOnOrdinals (ℳ : Structure.{u}) (function : ℳ.Domain → ℳ.Domain → Prop) : Prop :=
  ∀ α value,
    ℳ.IsLimitOrdinal α ∧ function α value →
      ∃ range, (∀ member, ℳ.mem member range ↔
          ∃ input, ℳ.mem input α ∧ function input member) ∧
        ℳ.IsUnionOf value range
/-- `function` 是序数类上的正规函数。 -/
noncomputable def IsNormalOrdinalFunction (ℳ : Structure.{u}) (function : ℳ.Domain → ℳ.Domain → Prop) : Prop :=
  ℳ.IsOrdinalClassFunction function ∧
    ℳ.IsIncreasingOnOrdinals function ∧
      ℳ.IsContinuousOnOrdinals function
namespace IsNormalOrdinalFunction
/-- 正规函数在非零极限以下各处的值都严格小于该极限处的函数值。 -/
private theoremₛ normal_image_mem_limit {ℳ : Structure.{u}}
    {f : ℳ.Domain → ℳ.Domain → Prop} (hN : ℳ.IsNormalOrdinalFunction f)
    {α L range : ℳ.Domain} (hL : ℳ.IsLimitOrdinal α)
    (hR : ∀ m, ℳ.mem m range ↔ ∃ i, ℳ.mem i α ∧ f i m)
    (hU : ℳ.IsUnionOf L range)
    {i v : ℳ.Domain} (hi : ℳ.mem i α) (hv : f i v) :
    ℳ.mem v L := by
  obtain_dep ⟨j, hj, hij⟩ := hL.2.2 i hi
  obtain_dep ⟨w, hw, _⟩ := hN.1.1 j (hL.1.mem hj)
  exact (hU v).mpr ⟨w, (hR w).mpr ⟨j, hj, hw⟩,
    hN.2.1 i j (hL.1.mem hi) (hL.1.mem hj) hij v w hv hw⟩
/-- 正规函数把非零极限序数映到非零极限序数。 -/
theoremₛ limit_value {ℳ : Structure.{u}}
    {function : ℳ.Domain → ℳ.Domain → Prop} (hNormal : ℳ.IsNormalOrdinalFunction function)
    {α value : ℳ.Domain} (hLimit : ℳ.IsLimitOrdinal α) (hValue : function α value) :
    ℳ.IsLimitOrdinal value := by
  obtain_dep ⟨range, hRange, hUnion⟩ := hNormal.2.2 α value ⟨hLimit, hValue⟩
  refine ⟨hNormal.1.2 α value hLimit.1 hValue, ?_, fun p hp => ?_⟩
  · obtain_dep ⟨i, hi⟩ := hLimit.2.1
    obtain_dep ⟨v, hv, _⟩ := hNormal.1.1 i (hLimit.1.mem hi)
    exact ⟨v, normal_image_mem_limit hNormal hLimit hRange hUnion hi hv⟩
  · obtain_dep ⟨c, hcR, hpc⟩ := (hUnion p).mp hp
    obtain_dep ⟨i, hi, hci⟩ := (hRange c).mp hcR
    exact ⟨c, normal_image_mem_limit hNormal hLimit hRange hUnion hi hci, hpc⟩
/-- 复合正规函数在极限处的成员可由某个指标及其中间像的复合值控制。 -/
private theoremₛ compose_limit_witness {ℳ : Structure.{u}}
    {outer inner : ℳ.Domain → ℳ.Domain → Prop}
    (hO : ℳ.IsNormalOrdinalFunction outer) (hI : ℳ.IsNormalOrdinalFunction inner)
    {limit innerLimit outerLimit v : ℳ.Domain}
    (hL : ℳ.IsLimitOrdinal limit) (hIL : inner limit innerLimit)
    (hOL : outer innerLimit outerLimit) (hv : ℳ.mem v outerLimit) :
    ∃ i iv cv, ℳ.mem i limit ∧ inner i iv ∧ outer iv cv ∧ ℳ.mem v cv := by
  have hIL_L := hI.limit_value hL hIL
  obtain_dep ⟨iR, hiR, hiU⟩ := hI.2.2 limit innerLimit ⟨hL, hIL⟩
  obtain_dep ⟨oR, hoR, hoU⟩ := hO.2.2 innerLimit outerLimit ⟨hIL_L, hOL⟩
  obtain_dep ⟨ov, hovR, hvo⟩ := (hoU v).mp hv
  obtain_dep ⟨ii, hii, hoii⟩ := (hoR ov).mp hovR
  obtain_dep ⟨iv, hivR, hiiv⟩ := (hiU ii).mp hii
  obtain_dep ⟨i, hi, hiv⟩ := (hiR iv).mp hivR
  have hivO := hI.1.2 i iv (hL.1.mem hi) hiv
  obtain_dep ⟨cv, hcv, _⟩ := hO.1.1 iv hivO
  exact ⟨i, iv, cv, hi, hiv, hcv, (hO.1.2 iv cv hivO hcv).transitive ov
    (hO.2.1 ii iv (hIL_L.1.mem hii) hivO hiiv ov cv hoii hcv) v hvo⟩
/--
两个正规函数在极限处复合时，按原极限指标收集复合值所得的并，
等于外层函数在内层极限值处的值。
-/
theoremₛ compose_limit_union_eq {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {outer inner : ℳ.Domain → ℳ.Domain → Prop}
    (hOuter : ℳ.IsNormalOrdinalFunction outer) (hInner : ℳ.IsNormalOrdinalFunction inner)
    {limit innerLimit outerLimit range composed : ℳ.Domain}
    (hLimit : ℳ.IsLimitOrdinal limit) (hInnerLimit : inner limit innerLimit)
    (hOuterLimit : outer innerLimit outerLimit)
    (hRange : ∀ member, ℳ.mem member range ↔
      ∃ index, ℳ.mem index limit ∧
        ∃ innerValue, inner index innerValue ∧ outer innerValue member)
    (hUnion : ℳ.IsUnionOf composed range) :
    composed = outerLimit := by
  have hIL := hInner.limit_value hLimit hInnerLimit
  obtain_dep ⟨iR, hiR, hiU⟩ := hInner.2.2 limit innerLimit ⟨hLimit, hInnerLimit⟩
  obtain_dep ⟨oR, hoR, hoU⟩ := hOuter.2.2 innerLimit outerLimit ⟨hIL, hOuterLimit⟩
  refine hExt.eq_of_same_members composed outerLimit fun v => ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain_dep ⟨cv, hcvR, hvc⟩ := (hUnion v).mp hv
    obtain_dep ⟨i, hi, iv, hiv, hov⟩ := (hRange cv).mp hcvR
    exact (hoU v).mpr ⟨cv, (hoR cv).mpr
      ⟨iv, normal_image_mem_limit hInner hLimit hiR hiU hi hiv, hov⟩, hvc⟩
  · obtain_dep ⟨i, iv, cv, hi, hiv, hcv, hvc⟩ :=
      compose_limit_witness hOuter hInner hLimit hInnerLimit hOuterLimit hv
    exact (hUnion v).mpr ⟨cv, (hRange cv).mpr ⟨i, hi, iv, hiv, hcv⟩, hvc⟩
/--
两对正规函数在极限以下逐点复合值相同，则第一对复合极限值的每个成员
也属于第二对复合极限值。
-/
theoremₛ compose_limit_member_of_pointwise_eq
    {ℳ : Structure.{u}}
    {firstOuter firstInner secondOuter secondInner : ℳ.Domain → ℳ.Domain → Prop}
    (hFirstOuter : ℳ.IsNormalOrdinalFunction firstOuter)
    (hFirstInner : ℳ.IsNormalOrdinalFunction firstInner)
    (hSecondOuter : ℳ.IsNormalOrdinalFunction secondOuter)
    (hSecondInner : ℳ.IsNormalOrdinalFunction secondInner)
    {limit firstInnerLimit firstLimit secondInnerLimit secondLimit : ℳ.Domain}
    (hLimit : ℳ.IsLimitOrdinal limit)
    (hFirstInnerLimit : firstInner limit firstInnerLimit)
    (hFirstLimit : firstOuter firstInnerLimit firstLimit)
    (hSecondInnerLimit : secondInner limit secondInnerLimit)
    (hSecondLimit : secondOuter secondInnerLimit secondLimit)
    (hPointwise : ∀ index, ℳ.mem index limit →
      ∀ firstInnerValue firstValue secondInnerValue secondValue,
        firstInner index firstInnerValue → firstOuter firstInnerValue firstValue →
        secondInner index secondInnerValue → secondOuter secondInnerValue secondValue →
          firstValue = secondValue)
    {value : ℳ.Domain} (hValue : ℳ.mem value firstLimit) :
    ℳ.mem value secondLimit := by
  obtain_dep ⟨i, fiv, fv, hi, hfiv, hfv, hvfv⟩ :=
    compose_limit_witness hFirstOuter hFirstInner hLimit hFirstInnerLimit hFirstLimit hValue
  obtain_dep ⟨siv, hsiv, _⟩ := hSecondInner.1.1 i (hLimit.1.mem hi)
  have hsivO := hSecondInner.1.2 i siv (hLimit.1.mem hi) hsiv
  obtain_dep ⟨sv, hsv, _⟩ := hSecondOuter.1.1 siv hsivO
  have hSIL := hSecondInner.limit_value hLimit hSecondInnerLimit
  have hsivL := hSecondInner.2.1 i limit (hLimit.1.mem hi) hLimit.1 hi siv secondInnerLimit hsiv hSecondInnerLimit
  have hsvL := hSecondOuter.2.1 siv secondInnerLimit hsivO hSIL.1 hsivL sv secondLimit hsv hSecondLimit
  exact (hSecondOuter.1.2 secondInnerLimit secondLimit hSIL.1 hSecondLimit).transitive sv hsvL value
    (hPointwise i hi fiv fv siv sv hfiv hfv hsiv hsv ▸ hvfv)
/-- 两对正规函数在极限以下逐点复合值相同，则它们的复合极限值相等。 -/
theoremₛ compose_limit_eq_of_pointwise_eq
    {ℳ : Structure.{u}} (hExt)
    {firstOuter firstInner secondOuter secondInner}
    (hFirstOuter hFirstInner hSecondOuter hSecondInner)
    {limit firstInnerLimit firstLimit secondInnerLimit secondLimit}
    (hLimit hFirstInnerLimit hFirstLimit hSecondInnerLimit hSecondLimit hPointwise) :
    firstLimit = secondLimit :=
  hExt.eq_of_same_members firstLimit secondLimit fun _ =>
    ⟨hFirstOuter.compose_limit_member_of_pointwise_eq hFirstInner hSecondOuter hSecondInner
       hLimit hFirstInnerLimit hFirstLimit hSecondInnerLimit hSecondLimit hPointwise,
     hSecondOuter.compose_limit_member_of_pointwise_eq hSecondInner hFirstOuter hFirstInner
       hLimit hSecondInnerLimit hSecondLimit hFirstInnerLimit hFirstLimit
       fun i hi _ _ _ _ hsiv hsv hfiv hfv =>
         (hPointwise i hi _ _ _ _ hfiv hfv hsiv hsv).symm⟩
end IsNormalOrdinalFunction
end Structure
namespace Definitional
namespace Project
namespace Formula
/-- 序数值序列公式与纸面语义一致。 -/
theoremₛ satisfies_isOrdinalValuedSequence_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (sequence length : Term depth) :
    satisfies env (isOrdinalValuedSequence 𝒞 sequence length) ↔
      ℳ.IsOrdinalValuedSequence 𝕀 (sequence.eval env) (length.eval env) := by
  simp only [isOrdinalValuedSequence, Structure.IsOrdinalValuedSequence,
    satisfies_conj_iff, satisfies_isSequenceOfLength_iff 𝕀 hExt,
    satisfies_forallMem_iff, satisfies_forall_iff, satisfies_imp_iff,
    satisfies_orderedPairMem_iff 𝕀, satisfies_isOrdinal_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  rfl

set_predicate_rule isOrdinalValuedSequence := satisfies_isOrdinalValuedSequence_iff

/-- 不下降序数序列公式与纸面语义一致。 -/
theoremₛ satisfies_isNondecreasingOrdinalSequence_iff
    .. {𝒞} (𝕀) (hExt) {depth} (env) (sequence length) :
    satisfies env (isNondecreasingOrdinalSequence 𝒞 sequence length) ↔
      ℳ.IsNondecreasingOrdinalSequence 𝕀 (sequence.eval env) (length.eval env) := by
  simp only [isNondecreasingOrdinalSequence, Structure.IsNondecreasingOrdinalSequence,
    satisfies_conj_iff, satisfies_isOrdinalValuedSequence_iff 𝕀 hExt,
    satisfies_forallMem_iff, satisfies_imp_iff, satisfies_forall_iff,
    satisfies_mem_iff, satisfies_orderedPairMem_iff 𝕀,
    lessOrEqual, related_membership, satisfies_disj_iff,
    satisfies_extensionalEq_iff_eq hExt,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, and_imp]
  rfl

set_predicate_rule isNondecreasingOrdinalSequence := satisfies_isNondecreasingOrdinalSequence_iff

/-- 严格递增序数序列公式与纸面语义一致。 -/
theoremₛ satisfies_isIncreasingOrdinalSequence_iff
    .. {𝒞} (𝕀) (hExt) {depth} (env) (sequence length) :
    satisfies env (isIncreasingOrdinalSequence 𝒞 sequence length) ↔
      ℳ.IsIncreasingOrdinalSequence 𝕀 (sequence.eval env) (length.eval env) := by
  simp only [isIncreasingOrdinalSequence, Structure.IsIncreasingOrdinalSequence,
    satisfies_conj_iff, satisfies_isOrdinalValuedSequence_iff 𝕀 hExt,
    satisfies_forallMem_iff, satisfies_imp_iff, satisfies_forall_iff,
    satisfies_mem_iff, satisfies_orderedPairMem_iff 𝕀,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, and_imp]
  rfl

set_predicate_rule isIncreasingOrdinalSequence := satisfies_isIncreasingOrdinalSequence_iff

/-- 序数序列极限公式与“值域之并”语义一致。 -/
theoremₛ satisfies_isOrdinalSequenceLimit_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hExt : Extensional ℳ)
    {depth : Nat} (env : Env ℳ depth) (limit sequence length : Term depth) :
    satisfies env (isOrdinalSequenceLimit 𝒞 limit sequence length) ↔
      ℳ.IsOrdinalSequenceLimit 𝕀 (limit.eval env) (sequence.eval env) (length.eval env) := by
  simp only [isOrdinalSequenceLimit, Structure.IsOrdinalSequenceLimit,
    satisfies_conj_iff, satisfies_exists_iff, satisfies_isOrdinal_iff,
    satisfies_isOrdinalValuedSequence_iff 𝕀 hExt,
    satisfies_isRange_iff 𝕀, satisfies_isUnion_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]

set_predicate_rule isOrdinalSequenceLimit := satisfies_isOrdinalSequenceLimit_iff

/-- 不下降序数序列极限公式与纸面定义一致。 -/
theoremₛ satisfies_isLimitOfNondecreasingOrdinalSequence_iff
    .. {𝒞} (𝕀) (hExt) {depth} (env) (limit sequence length) :
    satisfies env (isLimitOfNondecreasingOrdinalSequence 𝒞 limit sequence length) ↔
      ℳ.IsLimitOfNondecreasingOrdinalSequence 𝕀 (limit.eval env) (sequence.eval env) (length.eval env) := by
  simp only [isLimitOfNondecreasingOrdinalSequence,
    Structure.IsLimitOfNondecreasingOrdinalSequence,
    satisfies_conj_iff, satisfies_isNondecreasingOrdinalSequence_iff 𝕀 hExt,
    satisfies_isOrdinalSequenceLimit_iff 𝕀 hExt]

set_predicate_rule isLimitOfNondecreasingOrdinalSequence := satisfies_isLimitOfNondecreasingOrdinalSequence_iff

/-- 连续序数序列公式与纸面语义一致。 -/
theoremₛ satisfies_isContinuousOrdinalSequence_iff
    .. {𝒞} (𝕀) (hExt) {depth} (env) (sequence length) :
    satisfies env (isContinuousOrdinalSequence 𝒞 sequence length) ↔
      ℳ.IsContinuousOrdinalSequence 𝕀 (sequence.eval env) (length.eval env) := by
  simp only [isContinuousOrdinalSequence, Structure.IsContinuousOrdinalSequence,
    satisfies_conj_iff, satisfies_isOrdinalValuedSequence_iff 𝕀 hExt,
    satisfies_forallMem_iff, satisfies_forall_iff, satisfies_imp_iff,
    satisfies_exists_iff, satisfies_isLimitOrdinal_iff,
    satisfies_orderedPairMem_iff 𝕀, satisfies_isRestriction_iff 𝕀,
    satisfies_isRange_iff 𝕀, satisfies_isUnion_iff, Definitional.Term.eval_weaken]
  rfl

set_predicate_rule isContinuousOrdinalSequence := satisfies_isContinuousOrdinalSequence_iff

/-- 正规序列公式与纸面语义一致。 -/
theoremₛ satisfies_isNormalOrdinalSequence_iff
    .. {𝒞} (𝕀) (hExt) {depth} (env) (sequence length) :
    satisfies env (isNormalOrdinalSequence 𝒞 sequence length) ↔
      ℳ.IsNormalOrdinalSequence 𝕀 (sequence.eval env) (length.eval env) := by
  simp only [isNormalOrdinalSequence, Structure.IsNormalOrdinalSequence,
    satisfies_conj_iff, satisfies_isIncreasingOrdinalSequence_iff 𝕀 hExt,
    satisfies_isContinuousOrdinalSequence_iff 𝕀 hExt]

set_predicate_rule isNormalOrdinalSequence := satisfies_isNormalOrdinalSequence_iff

/-- 序数类函数公式与纸面语义一致。 -/
theoremₛ satisfies_isClassFunctionOnOrdinals_iff
    {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {parameterCount depth : Nat} (env : Env ℳ depth) (function : BinarySchema parameterCount) (parameters : TermVector parameterCount depth) :
    satisfies env (isClassFunctionOnOrdinals function parameters) ↔
      ℳ.IsClassFunctionOnOrdinals (function.denote (parameters.evalEnv env)) := by
  simp only [isClassFunctionOnOrdinals, Structure.IsClassFunctionOnOrdinals,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_exists_iff, satisfies_conj_iff,
    satisfies_isOrdinal_iff, satisfies_related_iff, satisfies_extensionalEq_iff_eq hExt,
    Definitional.Term.eval_newest, TermVector.evalEnv_weaken]
  constructor <;> intro h α hα <;> obtain_dep ⟨v, hv, hu⟩ := h α hα <;>
    exact ⟨v, hv, fun o ho => (hu o ho).symm⟩

set_predicate_rule isClassFunctionOnOrdinals := satisfies_isClassFunctionOnOrdinals_iff

/-- 序数值类函数公式与纸面语义一致。 -/
theoremₛ satisfies_isOrdinalClassFunction_iff
    .. (hExt) {parameterCount depth} (env) (function) (parameters) :
    satisfies env (isOrdinalClassFunction function parameters) ↔
      ℳ.IsOrdinalClassFunction (function.denote (parameters.evalEnv env)) := by
  simp only [isOrdinalClassFunction, Structure.IsOrdinalClassFunction,
    satisfies_conj_iff, satisfies_forall_iff, satisfies_imp_iff,
    satisfies_isClassFunctionOnOrdinals_iff hExt,
    satisfies_isOrdinal_iff, satisfies_related_iff,
    Definitional.Term.eval_newest, TermVector.evalEnv_weaken, and_imp]
  rfl

set_predicate_rule isOrdinalClassFunction := satisfies_isOrdinalClassFunction_iff

/-- 序数类上的严格递增公式与纸面语义一致。 -/
theoremₛ satisfies_isIncreasingOnOrdinals_iff
    {ℳ : Structure.{u}}
    {parameterCount depth : Nat} (env : Env ℳ depth) (function : BinarySchema parameterCount) (parameters : TermVector parameterCount depth) :
    satisfies env (isIncreasingOnOrdinals function parameters) ↔
      ℳ.IsIncreasingOnOrdinals (function.denote (parameters.evalEnv env)) := by
  simp only [isIncreasingOnOrdinals, Structure.IsIncreasingOnOrdinals,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_conj_iff,
    satisfies_isOrdinal_iff, satisfies_related_iff, satisfies_mem_iff,
    Definitional.Term.eval_newest, TermVector.evalEnv_weaken, and_imp]
  rfl

set_predicate_rule isIncreasingOnOrdinals := satisfies_isIncreasingOnOrdinals_iff

/-- 序数类上的连续公式与纸面语义一致。 -/
theoremₛ satisfies_isContinuousOnOrdinals_iff
    {ℳ : Structure.{u}}
    {parameterCount depth : Nat} (env : Env ℳ depth) (function : BinarySchema parameterCount) (parameters : TermVector parameterCount depth) :
    satisfies env (isContinuousOnOrdinals function parameters) ↔
      ℳ.IsContinuousOnOrdinals (function.denote (parameters.evalEnv env)) := by
  simp only [isContinuousOnOrdinals, Structure.IsContinuousOnOrdinals,
    satisfies_forall_iff, satisfies_imp_iff, satisfies_conj_iff,
    satisfies_exists_iff, satisfies_iff_iff, satisfies_mem_iff,
    satisfies_existsMem_iff, satisfies_isLimitOrdinal_iff,
    satisfies_related_iff, satisfies_isUnion_iff,
    Definitional.Term.eval_newest, TermVector.evalEnv_weaken]
  rfl

set_predicate_rule isContinuousOnOrdinals := satisfies_isContinuousOnOrdinals_iff

/-- 正规序数类函数公式与纸面语义一致。 -/
theoremₛ satisfies_isNormalOrdinalFunction_iff
    .. (hExt) {parameterCount depth} (env) (function) (parameters) :
    satisfies env (isNormalOrdinalFunction function parameters) ↔
      ℳ.IsNormalOrdinalFunction (function.denote (parameters.evalEnv env)) := by
  simp only [isNormalOrdinalFunction, Structure.IsNormalOrdinalFunction,
    satisfies_conj_iff, satisfies_isOrdinalClassFunction_iff hExt,
    satisfies_isIncreasingOnOrdinals_iff, satisfies_isContinuousOnOrdinals_iff]

set_predicate_rule isNormalOrdinalFunction := satisfies_isNormalOrdinalFunction_iff
end Formula
end Project
end Definitional
end SetTheory
end YesMetaZFC