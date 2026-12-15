import YesMetaZFC.SetTheory.Card.Arithmetic.Basic
import YesMetaZFC.SetTheory.Card.CantorBernstein
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.TaggedUnionConstruction
import YesMetaZFC.Tactic.Witness.Let
/-!
# 基数算术使用的等势构造
本层收集运算代表元之间的通用双射。第一组接口处理两个不交并上的分片映射；证明生成
的仍是模型内部函数图，并显式使用源、目标两侧的不交性排除交叉分支。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Definitional
namespace Project
namespace BinarySchema
/-- 在两个不交分量上分别使用给定函数图的值关系。 -/
noncomputable def disjointUnionValue (𝒞 : OrderedPairConvention) : BinarySchema 4 where
  code := closedₛ .disj (.conj (.mem (.bound 1) (.bound 4)) (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 2))) (.conj (.mem (.bound 1) (.bound 5))
      (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 3)))
/-- 分别映射两个坐标的笛卡尔积值关系。 -/
noncomputable def cartesianProductValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .existsE <| .existsE <| .existsE <| .existsE <|
    .conj (𝒞.code (.bound 5) (.bound 3) (.bound 2)) <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 1) (.bound 6)) <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 0) (.bound 7)) (𝒞.code (.bound 4) (.bound 1) (.bound 0))
/--
把序数笛卡尔积中的 `(left, right)` 映到序数乘法的第 `right` 块中偏移 `left`
的位置。
-/
noncomputable def ordinalMultiplicationValue (𝒞 : OrderedPairConvention) : BinarySchema 1 where
  code := closedₛ .existsE <| .existsE <| .existsE <|
    .conj (𝒞.code (.bound 4) (.bound 2) (.bound 1)) <|
    .conj (Formula.isOrdinalMultiplication 𝒞 (.bound 0) (.bound 5) (.bound 1)) (Formula.isOrdinalAddition 𝒞 (.bound 3) (.bound 0) (.bound 2))
/--
把后继中新加入的点送到零，把自然数整体后移一位，其余元素保持不变。
-/
noncomputable def successorAbsorptionValue : BinarySchema 3 where
  code := closedₛ .disj (.conj (Formula.extensionalEq (.bound 1) (.bound 2)) (Formula.extensionalEq (.bound 0) (.bound 4))) <|
    .disj (.conj (.mem (.bound 1) (.bound 3)) (Formula.isSuccessor (.bound 0) (.bound 1))) <|
      .conj (.neg <| Formula.extensionalEq (.bound 1) (.bound 2)) <|
        .conj (.neg <| .mem (.bound 1) (.bound 3)) (Formula.extensionalEq (.bound 0) (.bound 1))
/-- 交换坐标后分别应用给定双射的笛卡尔积值关系。 -/
noncomputable def swappedCartesianProductValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .existsE <| .existsE <| .existsE <| .existsE <|
    .conj (𝒞.code (.bound 5) (.bound 3) (.bound 2)) <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 0) (.bound 6)) <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 1) (.bound 7)) (𝒞.code (.bound 4) (.bound 1) (.bound 0))
/-- 把 `((a, b), c)` 重括号为 `(a, (b, c))`。 -/
noncomputable def associateCartesianProductValue (𝒞 : OrderedPairConvention) : BinarySchema 0 where
  code := closedₛ .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .conj (𝒞.code (.bound 1) (.bound 4) (.bound 3)) <|
    .conj (𝒞.code (.bound 6) (.bound 1) (.bound 2)) <|
    .conj (𝒞.code (.bound 0) (.bound 3) (.bound 2)) (𝒞.code (.bound 5) (.bound 4) (.bound 0))
/-- 把左结合的二元标签编码重括号为右结合编码。 -/
noncomputable def associateTaggedUnionValue (𝒞 : OrderedPairConvention) : BinarySchema 2 where
  code := closedₛ .disj (.existsE <| .existsE <|
      .conj (𝒞.code (.bound 3) (.bound 4) (.bound 1)) <|
      .conj (𝒞.code (.bound 1) (.bound 4) (.bound 0)) (𝒞.code (.bound 2) (.bound 4) (.bound 0))) <|
    .disj (.existsE <| .existsE <| .existsE <|
        .conj (𝒞.code (.bound 4) (.bound 5) (.bound 2)) <|
        .conj (𝒞.code (.bound 2) (.bound 6) (.bound 1)) <|
        .conj (𝒞.code (.bound 0) (.bound 5) (.bound 1)) (𝒞.code (.bound 3) (.bound 6) (.bound 0))) (.existsE <| .existsE <|
        .conj (𝒞.code (.bound 3) (.bound 5) (.bound 1)) <|
        .conj (𝒞.code (.bound 0) (.bound 5) (.bound 1)) (𝒞.code (.bound 2) (.bound 5) (.bound 0)))
end BinarySchema
namespace Formula
/-- 不交并分片值关系的纸面解释。 -/
theoremₛ denote_disjointUnionValue_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (env : Env ℳ 4) (input output : ℳ.Domain) :
    (BinarySchema.disjointUnionValue 𝒞).denote env input output ↔ (ℳ.mem input (env.bound 2) ∧
        ℳ.PairMember 𝕀 input output (env.bound 0)) ∨ (ℳ.mem input (env.bound 3) ∧
        ℳ.PairMember 𝕀 input output (env.bound 1)) := by
  simp only [BinarySchema.disjointUnionValue, schema_eval,
    Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,
    Formula.satisfies_orderedPairMem_iff 𝕀]
  rfl
/-- 笛卡尔积逐坐标值关系的纸面解释。 -/
theoremₛ denote_cartesianProductValue_iff
    .. (𝕀) (env : Env ℳ 2) (input output) :
    (BinarySchema.cartesianProductValue 𝒞).denote env input output ↔
      ∃ sourceLeft sourceRight targetLeft targetRight,
        𝕀.Codes input sourceLeft sourceRight ∧
          ℳ.PairMember 𝕀 sourceLeft targetLeft (env.bound 0) ∧
          ℳ.PairMember 𝕀 sourceRight targetRight (env.bound 1) ∧
          𝕀.Codes output targetLeft targetRight := by
  simp only [BinarySchema.cartesianProductValue, schema_eval,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff]
  rfl
/-- 序数乘法坐标值关系的纸面解释。 -/
theoremₛ denote_ordinalMultiplicationValue_iff
    .. (𝕀) (hExt : Extensional ℳ) (env : Env ℳ 1) (input output) :
    (BinarySchema.ordinalMultiplicationValue 𝒞).denote
        env input output ↔
      ∃ left right block,
        𝕀.Codes input left right ∧
          ℳ.IsOrdinalMultiplication 𝕀
            block (env.bound 0) right ∧
          ℳ.IsOrdinalAddition 𝕀 output block left := by
  simp only [BinarySchema.ordinalMultiplicationValue,
    schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, 𝕀.satisfies_code_iff,
    Formula.satisfies_isOrdinalMultiplication_iff 𝕀 hExt,
    Formula.satisfies_isOrdinalAddition_iff 𝕀 hExt]
  rfl
/-- 后继吸收值关系的纸面解释。 -/
theoremₛ denote_successorAbsorptionValue_iff
    .. (hExt) (env : Env ℳ 3) (input output) :
    BinarySchema.successorAbsorptionValue.denote env input output ↔ (input = env.bound 0 ∧ output = env.bound 2) ∨ (ℳ.mem input (env.bound 1) ∧
        ℳ.SuccessorOf output input) ∨ (input ≠ env.bound 0 ∧
        ¬ ℳ.mem input (env.bound 1) ∧ output = input) := by
  simp only [BinarySchema.successorAbsorptionValue,
    schema_eval, Formula.satisfies_disj_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_mem_iff,
    Formula.satisfies_isSuccessor_iff,
    Formula.satisfies_extensionalEq_iff_eq hExt]
  change ((input = env.bound 0 ∧ output = env.bound 2) ∨ (ℳ.mem input (env.bound 1) ∧
        ℳ.SuccessorOf output input) ∨ (input ≠ env.bound 0 ∧
        ¬ ℳ.mem input (env.bound 1) ∧ output = input)) ↔ _
  rfl
/-- 笛卡尔积交换坐标值关系的纸面解释。 -/
theoremₛ denote_swappedCartesianProductValue_iff
    .. (𝕀 env input output) :
    (BinarySchema.swappedCartesianProductValue 𝒞).denote env input output ↔
      ∃ sourceLeft sourceRight targetLeft targetRight,
        𝕀.Codes input sourceLeft sourceRight ∧
          ℳ.PairMember 𝕀 sourceLeft targetRight (env.bound 0) ∧
          ℳ.PairMember 𝕀 sourceRight targetLeft (env.bound 1) ∧
          𝕀.Codes output targetLeft targetRight := by
  simp only [BinarySchema.swappedCartesianProductValue,
    schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff 𝕀,
    𝕀.satisfies_code_iff]
  rfl
/-- 笛卡尔积重括号值关系的纸面解释。 -/
theoremₛ denote_associateCartesianProductValue_iff
    .. (𝕀) (env : Env ℳ 0) (input output) :
    (BinarySchema.associateCartesianProductValue 𝒞).denote
        env input output ↔
      ∃ left middle right leftPair rightPair,
        𝕀.Codes leftPair left middle ∧
          𝕀.Codes input leftPair right ∧
          𝕀.Codes rightPair middle right ∧
          𝕀.Codes output left rightPair := by
  simp only [BinarySchema.associateCartesianProductValue,
    schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,
    𝕀.satisfies_code_iff]
  rfl
/-- 带标签不交并重括号值关系的纸面解释。 -/
theoremₛ denote_associateTaggedUnionValue_iff
    .. (𝕀 env input output) :
    (BinarySchema.associateTaggedUnionValue 𝒞).denote
        env input output ↔ (∃ inner value,
        𝕀.Codes input (env.bound 0) inner ∧
          𝕀.Codes inner (env.bound 0) value ∧
          𝕀.Codes output (env.bound 0) value) ∨ (∃ inner value innerOutput,
        𝕀.Codes input (env.bound 0) inner ∧
          𝕀.Codes inner (env.bound 1) value ∧
          𝕀.Codes innerOutput (env.bound 0) value ∧
          𝕀.Codes output (env.bound 1) innerOutput) ∨ (∃ value innerOutput,
        𝕀.Codes input (env.bound 1) value ∧
          𝕀.Codes innerOutput (env.bound 1) value ∧
          𝕀.Codes output (env.bound 1) innerOutput) := by
  simp only [BinarySchema.associateTaggedUnionValue,
    schema_eval, Formula.satisfies_disj_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    𝕀.satisfies_code_iff]
  rfl
end Formula
end Project
end Definitional
namespace ZF
/-- 两个分量上的单射可逐段拼成两个不交并之间的单射。 -/
private theorem exists_unionOfTwo_injection
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {source target sourceLeft sourceRight targetLeft targetRight
      leftFunction rightFunction : ℳ.Domain}
    (hSourceUnion : ℳ.IsUnionOfTwo source sourceLeft sourceRight)
    (hTargetUnion : ℳ.IsUnionOfTwo target targetLeft targetRight)
    (hSourceDisjoint : ℳ.IsDisjoint sourceLeft sourceRight)
    (hTargetDisjoint : ℳ.IsDisjoint targetLeft targetRight)
    (hLeft : ℳ.IsSetInjectionFromTo 𝕀 leftFunction sourceLeft targetLeft)
    (hRight : ℳ.IsSetInjectionFromTo 𝕀 rightFunction sourceRight targetRight) :
    ℳ.CardinalLessOrEqual 𝕀 source target := by
  let env : Env ℳ 4 := ⟨Fin.cases leftFunction <| Fin.cases rightFunction <|
    Fin.cases sourceLeft <| Fin.cases sourceRight Fin.elim0,
    fun _ => Classical.choice ℳ.nonempty⟩
  have sat := Definitional.Project.Formula.denote_disjointUnionValue_iff 𝕀 env
  letₛ (point) f := ⟪input ∈ source ↦ output ∈ target | sat(input, output)⟫ using 𝕀 with fn, law
  case value =>
    intro input hInput
    rcases (hSourceUnion input).mp hInput with hL | hR
    · obtain_dep ⟨output, _, hPair⟩ := hLeft.1.2.2 input hL
      refine ⟨output, (hTargetUnion output).mpr <| Or.inl <| hLeft.1.output_mem_of_pairMember hPair,
        Or.inl ⟨hL, hPair⟩, ?_⟩
      rintro second (hSecond | hSecond)
      · exact hLeft.1.1.2 input output second hPair hSecond.2
      · exact False.elim <| hSourceDisjoint input ⟨hL, hSecond.1⟩
    · obtain_dep ⟨output, _, hPair⟩ := hRight.1.2.2 input hR
      refine ⟨output, (hTargetUnion output).mpr <| Or.inr <| hRight.1.output_mem_of_pairMember hPair,
        Or.inr ⟨hR, hPair⟩, ?_⟩
      rintro second (hSecond | hSecond)
      · exact False.elim <| hSourceDisjoint input ⟨hSecond.1, hR⟩
      · exact hRight.1.1.2 input output second hPair hSecond.2
  refine ⟨f, fn, ?_⟩
  intro first second output hFirst hSecond
  obtain_dep ⟨_, hF⟩ := (law first output).mp hFirst
  obtain_dep ⟨_, hS⟩ := (law second output).mp hSecond
  rcases hF with hFL | hFR <;> rcases hS with hSL | hSR
  · exact hLeft.2 first second output hFL.2 hSL.2
  · exact False.elim <| hTargetDisjoint output
      ⟨hLeft.1.output_mem_of_pairMember hFL.2, hRight.1.output_mem_of_pairMember hSR.2⟩
  · exact False.elim <| hTargetDisjoint output
      ⟨hLeft.1.output_mem_of_pairMember hSL.2, hRight.1.output_mem_of_pairMember hFR.2⟩
  · exact hRight.2 first second output hFR.2 hSR.2

/--
两个分量上的双射可逐段拼成两个不交并之间的双射。
-/
theoremₛ equinumerous_unionOfTwo
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {source target sourceLeft sourceRight targetLeft targetRight
      leftFunction rightFunction : ℳ.Domain} (hSourceUnion :
      ℳ.IsUnionOfTwo source sourceLeft sourceRight) (hTargetUnion :
      ℳ.IsUnionOfTwo target targetLeft targetRight) (hSourceDisjoint :
      ℳ.IsDisjoint sourceLeft sourceRight) (hTargetDisjoint :
      ℳ.IsDisjoint targetLeft targetRight) (hLeft :
      ℳ.IsSetBijectionFromTo 𝕀
        leftFunction sourceLeft targetLeft) (hRight :
      ℳ.IsSetBijectionFromTo 𝕀
        rightFunction sourceRight targetRight) :
    ℳ.Equinumerous 𝕀 source target := by
  obtain ⟨invLeft, hInvLeft⟩ := exists_inverseBijection hZF 𝕀 hLeft
  obtain ⟨invRight, hInvRight⟩ := exists_inverseBijection hZF 𝕀 hRight
  exact equinumerous_of_cardinalLessOrEqual hZF 𝕀
    (exists_unionOfTwo_injection hZF 𝕀 hSourceUnion hTargetUnion hSourceDisjoint hTargetDisjoint
      hLeft.1 hRight.1)
    (exists_unionOfTwo_injection hZF 𝕀 hTargetUnion hSourceUnion hTargetDisjoint hSourceDisjoint
      hInvLeft.1 hInvRight.1)
/-- 固定标签的有序对行与原集合等势。 -/
theoremₛ equinumerous_cartesianRow
    .. (hZF)
    {𝒞} (𝕀)
    {tag set row} (hRow : ∀ pair, ℳ.mem pair row ↔
      ∃ value, ℳ.mem value set ∧
        𝕀.Codes pair tag value) :
    ℳ.Equinumerous 𝕀 set row := by
  let env : Env ℳ 1 := ⟨fun _ => tag, fun _ => Classical.choice ℳ.nonempty⟩
  have sat := Definitional.Project.Formula.denote_orderedPairWithLeft_iff 𝕀 env
  letₛ (point) f := ⟪value ∈ set ↦ pair ∈ row | sat(value, pair)⟫ using 𝕀 with fn, law
  case value =>
    intro value hValue
    obtain_dep ⟨pair, hCode⟩ := 𝕀.total tag value
    exact ⟨pair, (hRow pair).mpr ⟨value, hValue, hCode⟩, hCode, fun _ hCode' => 𝕀.unique hCode hCode'⟩
  refine ⟨f, ⟨fn, ?_⟩, ?_⟩
  · intro first second pair hFirst hSecond
    obtain_dep ⟨_, hF⟩ := (law first pair).mp hFirst
    obtain_dep ⟨_, hS⟩ := (law second pair).mp hSecond
    exact (𝕀.injective hF hS).2
  · intro pair hPair
    obtain_dep ⟨value, hValue, hCode⟩ := (hRow pair).mp hPair
    exact ⟨value, hValue, (law value pair).mpr ⟨hValue, hCode⟩⟩
/--
任意不交并可沿分量等势正规化为带标签不交并。
-/
theoremₛ equinumerous_unionToTaggedUnion
    .. (hZF)
    {𝒞} (𝕀)
    {source sourceLeft sourceRight target leftTag rightTag targetLeft targetRight} (hSourceUnion hSourceDisjoint) (hTarget :
      ℳ.IsTaggedUnion 𝕀
        target leftTag rightTag targetLeft targetRight) (hLeft :
      ℳ.Equinumerous 𝕀 sourceLeft targetLeft) (hRight :
      ℳ.Equinumerous 𝕀 sourceRight targetRight) :
    ℳ.Equinumerous 𝕀 source target := by
  obtain_dep ⟨_, _, hTargetLeftCopy, hTargetRightCopy, hTargetDisjoint, hTargetUnion⟩ := hTarget
  obtain ⟨_, hLeftFunction⟩ := hLeft.trans hZF 𝕀 <| equinumerous_cartesianRow hZF 𝕀 hTargetLeftCopy
  obtain ⟨_, hRightFunction⟩ := hRight.trans hZF 𝕀 <| equinumerous_cartesianRow hZF 𝕀 hTargetRightCopy
  balance [equinumerous_unionOfTwo]
/-- 两个坐标上的单射逐点诱导笛卡尔积之间的单射。 -/
theoremₛ exists_cartesianProductInjection
    .. (hZF)
    {𝒞} (𝕀)
    {source target sourceLeft sourceRight targetLeft targetRight leftFunction rightFunction} (hSourceProduct :
      ℳ.IsCartesianProduct 𝕀 source sourceLeft sourceRight) (hTargetProduct :
      ℳ.IsCartesianProduct 𝕀 target targetLeft targetRight) (hLeft :
      ℳ.IsSetInjectionFromTo 𝕀
        leftFunction sourceLeft targetLeft) (hRight :
      ℳ.IsSetInjectionFromTo 𝕀
        rightFunction sourceRight targetRight) :
    ∃ function,
      ℳ.IsSetInjectionFromTo 𝕀 function source target := by
  let env : Env ℳ 2 := ⟨Fin.cases leftFunction <| Fin.cases rightFunction Fin.elim0,
    fun _ => Classical.choice ℳ.nonempty⟩
  have sat := Definitional.Project.Formula.denote_cartesianProductValue_iff 𝕀 env
  letₛ (point) f := ⟪p ∈ source ↦ q ∈ target | sat(p, q)⟫ using 𝕀 with fn, law
  case value =>
    intro input hInput
    obtain_dep ⟨a, ha, b, hb, hab⟩ := (hSourceProduct input).mp hInput
    obtain_dep ⟨c, _, hfa⟩ := hLeft.1.2.2 a ha
    obtain_dep ⟨d, _, hgb⟩ := hRight.1.2.2 b hb
    obtain_dep ⟨output, hcd⟩ := 𝕀.total c d
    refine ⟨output, (hTargetProduct output).mpr
      ⟨c, hLeft.1.output_mem_of_pairMember hfa, d, hRight.1.output_mem_of_pairMember hgb, hcd⟩,
      ⟨a, b, c, d, hab, hfa, hgb, hcd⟩, ?_⟩
    rintro output' ⟨a', b', c', d', hab', hfa', hgb', hcd'⟩
    obtain ⟨rfl, rfl⟩ := 𝕀.injective hab hab'
    obtain rfl := hLeft.1.1.2 a c c' hfa hfa'
    obtain rfl := hRight.1.1.2 b d d' hgb hgb'
    exact 𝕀.unique hcd hcd'
  refine ⟨f, fn, ?_⟩
  intro first second output hFirst hSecond
  obtain_dep ⟨_, a, b, c, d, hab, hfa, hgb, hcd⟩ := (law first output).mp hFirst
  obtain_dep ⟨_, a', b', c', d', hab', hfa', hgb', hcd'⟩ := (law second output).mp hSecond
  obtain ⟨rfl, rfl⟩ := 𝕀.injective hcd hcd'
  obtain rfl := hLeft.2 a a' c hfa hfa'
  obtain rfl := hRight.2 b b' d hgb hgb'
  exact 𝕀.unique hab hab'
/--
两个坐标上的双射逐点诱导笛卡尔积之间的双射。
-/
theoremₛ equinumerous_cartesianProduct
    .. (hZF)
    {𝒞} (𝕀)
    {source target sourceLeft sourceRight targetLeft targetRight leftFunction rightFunction} (hSourceProduct hTargetProduct) (hLeft :
      ℳ.IsSetBijectionFromTo 𝕀
        leftFunction sourceLeft targetLeft) (hRight :
      ℳ.IsSetBijectionFromTo 𝕀
        rightFunction sourceRight targetRight) :
    ℳ.Equinumerous 𝕀 source target := by
  obtain ⟨invLeft, hInvLeft⟩ := exists_inverseBijection hZF 𝕀 hLeft
  obtain ⟨invRight, hInvRight⟩ := exists_inverseBijection hZF 𝕀 hRight
  exact equinumerous_of_cardinalLessOrEqual hZF 𝕀
    (exists_cartesianProductInjection hZF 𝕀 hSourceProduct hTargetProduct hLeft.1 hRight.1)
    (exists_cartesianProductInjection hZF 𝕀 hTargetProduct hSourceProduct hInvLeft.1 hInvRight.1)
/--
序数乘法的递归值与对应笛卡尔积等势。
函数图由序数乘法块及块内加法余项的对象语言关系收集，因而得到真正的模型内部双射。
-/
theoremₛ equinumerous_cartesianProduct_ordinalMultiplication
    .. (hZF)
    {𝒞} (𝕀)
    {left right cartesian product} (hLeft : ℳ.IsOrdinal left) (hRight : ℳ.IsOrdinal right) (hCartesian :
      ℳ.IsCartesianProduct 𝕀 cartesian left right) (hProduct :
      ℳ.IsOrdinalMultiplication 𝕀 product left right) :
    ℳ.Equinumerous 𝕀 cartesian product := by
  let env : Env ℳ 1 := ⟨fun _ => left, fun _ => Classical.choice ℳ.nonempty⟩
  have sat := Definitional.Project.Formula.denote_ordinalMultiplicationValue_iff 𝕀 hZF.1 env
  have coords {input a b} (hInput : ℳ.mem input cartesian) (hCode : 𝕀.Codes input a b) :
      ℳ.mem a left ∧ ℳ.mem b right := by
    obtain_dep ⟨a', ha', b', hb', hCode'⟩ := (hCartesian input).mp hInput
    obtain ⟨rfl, rfl⟩ := 𝕀.injective hCode hCode'
    exact ⟨ha', hb'⟩
  letₛ (point) f := ⟪input ∈ cartesian ↦ output ∈ product | sat(input, output)⟫ using 𝕀 with fn, law
  case value =>
    intro input hInput
    obtain_dep ⟨a, ha, b, hb, hab⟩ := (hCartesian input).mp hInput
    obtain_dep ⟨block, hBlock, hBlockUniq⟩ := ordinalMultiplication_existsUnique hZF 𝕀 left (hRight.mem hb)
    obtain_dep ⟨output, hOutput, hOutputUniq⟩ := ordinalAddition_existsUnique hZF 𝕀 block (hLeft.mem ha)
    refine ⟨output, (ordinalMultiplication_mem_iff hZF 𝕀 hLeft hRight hProduct).mpr
      ⟨b, hb, block, hBlock, a, ha, hOutput⟩, ⟨a, b, block, hab, hBlock, hOutput⟩, ?_⟩
    rintro output' ⟨a', b', block', hab', hBlock', hOutput'⟩
    obtain ⟨rfl, rfl⟩ := 𝕀.injective hab hab'
    obtain rfl := hBlockUniq block' hBlock'
    exact (hOutputUniq output' hOutput').symm
  refine ⟨f, ⟨fn, ?_⟩, ?_⟩
  · intro first second output hFirst hSecond
    obtain_dep ⟨hFirstIn, a, b, block, hab, hBlock, hOut⟩ := (law first output).mp hFirst
    obtain_dep ⟨hSecondIn, a', b', block', hab', hBlock', hOut'⟩ := (law second output).mp hSecond
    obtain ⟨ha, hb⟩ := coords hFirstIn hab
    obtain ⟨ha', hb'⟩ := coords hSecondIn hab'
    obtain ⟨rfl, rfl⟩ := ordinalMultiplication_block_coordinates_unique hZF 𝕀 hLeft ⟨a, ha⟩
      (hRight.mem hb) (hRight.mem hb') hBlock hBlock' ha ha' hOut hOut'
    exact 𝕀.unique hab hab'
  · intro output hOutput
    obtain_dep ⟨b, hb, block, hBlock, a, ha, hOut⟩ :=
      (ordinalMultiplication_mem_iff hZF 𝕀 hLeft hRight hProduct).mp hOutput
    obtain_dep ⟨input, hab⟩ := 𝕀.total a b
    have hInput := (hCartesian input).mpr ⟨a, ha, b, hb, hab⟩
    exact ⟨input, hInput, (law input output).mpr ⟨hInput, a, b, block, hab, hBlock, hOut⟩⟩
/--
若 `ω` 包含于 `set`，则 `set` 的集合后继仍与 `set` 等势。
正向单射把新点送到零、把自然数后移一位，并在 `set \ ω` 上保持恒等；反向单射取
后继中的自然包含。
-/
theoremₛ equinumerous_successor_of_omegaSubset
    .. (hZF)
    {𝒞} (𝕀)
    {ω set successor} (hω : ℳ.IsOmega ω) (hOmegaSubset : ℳ.MemberSubset ω set) (hSuccessor : ℳ.SuccessorOf successor set) :
    ℳ.Equinumerous 𝕀 successor set := by
  obtain_dep ⟨zero, hZero, hZeroOmega⟩ := hω.1.1
  have hZeroSet : ℳ.mem zero set := hOmegaSubset zero hZeroOmega
  have hSetNotOmega : ¬ ℳ.mem set ω := fun h => KP.mem_irrefl_d (ZF.modelsKP hZF) set (hOmegaSubset set h)
  let env : Env ℳ 3 := ⟨Fin.cases set <| Fin.cases ω <| Fin.cases zero Fin.elim0,
    fun _ => Classical.choice ℳ.nonempty⟩
  have sat input output :
      Definitional.Project.BinarySchema.successorAbsorptionValue.denote env input output ↔
        (input = set ∧ output = zero) ∨ (ℳ.mem input ω ∧ ℳ.SuccessorOf output input) ∨
          (input ≠ set ∧ ¬ ℳ.mem input ω ∧ output = input) :=
    Definitional.Project.Formula.denote_successorAbsorptionValue_iff hZF.1 env input output
  have hSuccessorToSet : ℳ.CardinalLessOrEqual 𝕀 successor set := by
    letₛ (point) f := ⟪input ∈ successor ↦ output ∈ set | sat(input, output)⟫ using 𝕀 with fn, law
    case value =>
      intro input hInput
      by_cases hSet : input = set
      · refine ⟨zero, hZeroSet, Or.inl ⟨hSet, rfl⟩, ?_⟩
        rintro output' (⟨_, rfl⟩ | ⟨hOm, _⟩ | ⟨hNe, _⟩)
        · rfl
        · exact absurd (hSet ▸ hOm) hSetNotOmega
        · exact absurd hSet hNe
      · by_cases hOm : ℳ.mem input ω
        · obtain_dep ⟨shifted, hShifted, hShiftedOm⟩ := hω.1.2 input hOm
          refine ⟨shifted, hOmegaSubset shifted hShiftedOm, Or.inr <| Or.inl ⟨hOm, hShifted⟩, ?_⟩
          rintro output' (⟨hEq, _⟩ | ⟨_, hS'⟩ | ⟨_, hNotOm, _⟩)
          · exact absurd hEq hSet
          · exact Structure.SuccessorOf.eq hZF.1 hShifted hS'
          · exact absurd hOm hNotOm
        · have hInSet : ℳ.mem input set := by
            rcases (hSuccessor input).mp hInput with h | h
            · exact h
            · exact absurd (hZF.1.eq_of_same_members input set h) hSet
          refine ⟨input, hInSet, Or.inr <| Or.inr ⟨hSet, hOm, rfl⟩, ?_⟩
          rintro output' (⟨hEq, _⟩ | ⟨hInOm, _⟩ | ⟨_, _, rfl⟩)
          · exact absurd hEq hSet
          · exact absurd hInOm hOm
          · rfl
    refine ⟨f, fn, ?_⟩
    have succ_not_zero {x y} (hx : ℳ.mem x ω) (hy : ℳ.SuccessorOf y x) : y ≠ zero := fun h =>
      hZero x (h ▸ hy.predecessor_mem)
    have succ_mem_omega {x y} (hx : ℳ.mem x ω) (hy : ℳ.SuccessorOf y x) : ℳ.mem y ω := by
      obtain_dep ⟨s, hs, hsOm⟩ := hω.1.2 x hx
      exact Structure.SuccessorOf.eq hZF.1 hy hs ▸ hsOm
    intro first second output hFirst hSecond
    obtain_dep ⟨_, hF⟩ := (law first output).mp hFirst
    obtain_dep ⟨_, hS⟩ := (law second output).mp hSecond
    rcases hF with ⟨rfl, rfl⟩ | ⟨hF, hFS⟩ | ⟨_, hF, rfl⟩ <;>
      rcases hS with ⟨rfl, hEq⟩ | ⟨hS, hSS⟩ | ⟨_, hS, rfl⟩
    · rfl
    · exact absurd rfl (succ_not_zero hS hSS)
    · exact absurd hZeroOmega hS
    · exact absurd hEq (succ_not_zero hF hFS)
    · balance [Structure.SuccessorOf.predecessor_eq hZF.1, hω.members_areOrdinals, ZF.modelsKP,
        hF, hFS, hSS]
    · exact absurd (succ_mem_omega hF hFS) hS
    · exact absurd (hEq ▸ hZeroOmega) hF
    · exact absurd (succ_mem_omega hS hSS) hF
    · rfl
  have hSetToSuccessor : ℳ.CardinalLessOrEqual 𝕀 set successor :=
    exists_inclusionInjection hZF 𝕀 fun value hValue => (hSuccessor value).mpr <| Or.inl hValue
  balance [equinumerous_of_cardinalLessOrEqual]
/--
笛卡尔积在右坐标的带标签不交并上分配到两个分量。
-/
theoremₛ equinumerous_productOverTaggedUnion
    .. (hZF)
    {𝒞} (𝕀)
    {left rightLeft rightRight rightUnion source leftProduct rightProduct target leftTag rightTag} (hRightUnion :
      ℳ.IsTaggedUnion 𝕀
        rightUnion leftTag rightTag rightLeft rightRight) (hSource :
      ℳ.IsCartesianProduct 𝕀 source left rightUnion) (hLeftProduct :
      ℳ.IsCartesianProduct 𝕀 leftProduct left rightLeft) (hRightProduct :
      ℳ.IsCartesianProduct 𝕀 rightProduct left rightRight) (hTarget :
      ℳ.IsTaggedUnion 𝕀
        target leftTag rightTag leftProduct rightProduct) :
    ℳ.Equinumerous 𝕀 source target := by
  obtain_dep ⟨rightLeftCopy, rightRightCopy, hRightLeftCopy, hRightRightCopy, hRightDisjoint, hRightUnion⟩ :=
    hRightUnion
  letₛ sourceLeft := ⟪left × rightLeftCopy⟫ using 𝕀
  letₛ sourceRight := ⟪left × rightRightCopy⟫ using 𝕀
  have hSourceUnion := hSource.union_right hsourceLeft hsourceRight hRightUnion
  have hSourceDisjoint := hsourceLeft.disjoint_right hsourceRight hRightDisjoint
  obtain ⟨_, hLeftIdentity⟩ := Structure.Equinumerous.refl hZF 𝕀 left
  obtain ⟨_, hRightLeftFunction⟩ := (equinumerous_cartesianRow hZF 𝕀 hRightLeftCopy).symm hZF 𝕀
  obtain ⟨_, hRightRightFunction⟩ := (equinumerous_cartesianRow hZF 𝕀 hRightRightCopy).symm hZF 𝕀
  balance [equinumerous_unionToTaggedUnion, equinumerous_cartesianProduct]
/-- 交换坐标后分别应用两个单射，诱导笛卡尔积之间的单射。 -/
private theorem exists_swappedCartesianProductInjection
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {source target sourceLeft sourceRight targetLeft targetRight
      leftFunction rightFunction : ℳ.Domain}
    (hSourceProduct : ℳ.IsCartesianProduct 𝕀 source sourceLeft sourceRight)
    (hTargetProduct : ℳ.IsCartesianProduct 𝕀 target targetLeft targetRight)
    (hLeft : ℳ.IsSetInjectionFromTo 𝕀 leftFunction sourceLeft targetRight)
    (hRight : ℳ.IsSetInjectionFromTo 𝕀 rightFunction sourceRight targetLeft) :
    ℳ.CardinalLessOrEqual 𝕀 source target := by
  let env : Env ℳ 2 := ⟨Fin.cases leftFunction <| Fin.cases rightFunction Fin.elim0,
    fun _ => Classical.choice ℳ.nonempty⟩
  have sat := Definitional.Project.Formula.denote_swappedCartesianProductValue_iff 𝕀 env
  letₛ (point) f := ⟪p ∈ source ↦ q ∈ target | sat(p, q)⟫ using 𝕀 with fn, law
  case value =>
    intro input hInput
    obtain_dep ⟨a, ha, b, hb, hab⟩ := (hSourceProduct input).mp hInput
    obtain_dep ⟨d, _, hfa⟩ := hLeft.1.2.2 a ha
    obtain_dep ⟨c, _, hgb⟩ := hRight.1.2.2 b hb
    obtain_dep ⟨output, hcd⟩ := 𝕀.total c d
    refine ⟨output, (hTargetProduct output).mpr
      ⟨c, hRight.1.output_mem_of_pairMember hgb, d, hLeft.1.output_mem_of_pairMember hfa, hcd⟩,
      ⟨a, b, c, d, hab, hfa, hgb, hcd⟩, ?_⟩
    rintro output' ⟨a', b', c', d', hab', hfa', hgb', hcd'⟩
    obtain ⟨rfl, rfl⟩ := 𝕀.injective hab hab'
    obtain rfl := hLeft.1.1.2 a d d' hfa hfa'
    obtain rfl := hRight.1.1.2 b c c' hgb hgb'
    exact 𝕀.unique hcd hcd'
  refine ⟨f, fn, ?_⟩
  intro first second output hFirst hSecond
  obtain_dep ⟨_, a, b, c, d, hab, hfa, hgb, hcd⟩ := (law first output).mp hFirst
  obtain_dep ⟨_, a', b', c', d', hab', hfa', hgb', hcd'⟩ := (law second output).mp hSecond
  obtain ⟨rfl, rfl⟩ := 𝕀.injective hcd hcd'
  obtain rfl := hLeft.2 a a' d hfa hfa'
  obtain rfl := hRight.2 b b' c hgb hgb'
  exact 𝕀.unique hab hab'
/--
交换两个坐标，并在交换后的对应坐标上应用双射。
-/
theoremₛ equinumerous_swappedCartesianProduct
    .. (hZF)
    {𝒞} (𝕀)
    {source target sourceLeft sourceRight targetLeft targetRight leftFunction rightFunction} (hSourceProduct hTargetProduct) (hLeft :
      ℳ.IsSetBijectionFromTo 𝕀
        leftFunction sourceLeft targetRight) (hRight :
      ℳ.IsSetBijectionFromTo 𝕀
        rightFunction sourceRight targetLeft) :
    ℳ.Equinumerous 𝕀 source target := by
  obtain ⟨invLeft, hInvLeft⟩ := exists_inverseBijection hZF 𝕀 hLeft
  obtain ⟨invRight, hInvRight⟩ := exists_inverseBijection hZF 𝕀 hRight
  exact equinumerous_of_cardinalLessOrEqual hZF 𝕀
    (exists_swappedCartesianProductInjection hZF 𝕀 hSourceProduct hTargetProduct hLeft.1 hRight.1)
    (exists_swappedCartesianProductInjection hZF 𝕀 hTargetProduct hSourceProduct hInvRight.1 hInvLeft.1)
/--
定义域与值域分别等势时，相应的函数集等势。
-/
theoremₛ equinumerous_functionSpace
    .. (hZF)
    {𝒞} (𝕀)
    {sourceSpace targetSpace sourceDomain sourceBase targetDomain targetBase} (hSourceSpace :
      ℳ.IsFunctionSpace 𝕀 sourceSpace sourceDomain sourceBase) (hTargetSpace :
      ℳ.IsFunctionSpace 𝕀 targetSpace targetDomain targetBase) (hDomain :
      ℳ.Equinumerous 𝕀 sourceDomain targetDomain) (hBase :
      ℳ.Equinumerous 𝕀 sourceBase targetBase) :
    ℳ.Equinumerous 𝕀 sourceSpace targetSpace := by
  obtain ⟨_, hDomainMap⟩ := hDomain
  obtain ⟨_, hBaseMap⟩ := hBase
  obtain ⟨_, hForward⟩ := exists_functionSpaceTransportInjection hZF 𝕀 hSourceSpace hTargetSpace hDomainMap hBaseMap.1
  obtain ⟨_, hInverseDomainMap⟩ := exists_inverseBijection hZF 𝕀 hDomainMap
  obtain ⟨_, hInverseBaseMap⟩ := exists_inverseBijection hZF 𝕀 hBaseMap
  obtain ⟨_, hReverse⟩ :=
    exists_functionSpaceTransportInjection hZF 𝕀 hTargetSpace hSourceSpace hInverseDomainMap hInverseBaseMap.1
  balance [equinumerous_of_injections]
/-- 笛卡尔积的重括号双射及其实际逐项条目。 -/
theoremₛ exists_associatedCartesianProduct_l
    .. (hZF)
    {𝒞} (𝕀)
    {A B C L P R Q}
    (left : ℳ.IsCartesianProduct 𝕀 L A B) (src : ℳ.IsCartesianProduct 𝕀 P L C)
    (right : ℳ.IsCartesianProduct 𝕀 R B C) (dst : ℳ.IsCartesianProduct 𝕀 Q A R) :
    ∃ f, ℳ.IsSetBijectionFromTo 𝕀 f P Q ∧
      ∀ p q, ℳ.PairMember 𝕀 p q f ↔ ℳ.mem p P ∧
        ∃ a b c l r, 𝕀.Codes l a b ∧ 𝕀.Codes p l c ∧ 𝕀.Codes r b c ∧ 𝕀.Codes q a r := by
  let ρ : Env ℳ 0 := ⟨Fin.elim0, fun _ => P⟩
  let φ := Definitional.Project.BinarySchema.associateCartesianProductValue 𝒞
  have sat p q : φ.denote ρ p q ↔ ∃ a b c l r,
      𝕀.Codes l a b ∧ 𝕀.Codes p l c ∧ 𝕀.Codes r b c ∧ 𝕀.Codes q a r :=
    Definitional.Project.Formula.denote_associateCartesianProductValue_iff 𝕀 ρ p q
  letₛ (point) f := ⟪p ∈ P ↦ q ∈ Q | sat(p, q)⟫ using 𝕀 with fn, law
  case value =>
    intro p hp
    obtain_dep ⟨l, hl, c, hc, lc⟩ := (src p).mp hp
    obtain_dep ⟨a, ha, b, hb, ab⟩ := (left l).mp hl
    obtain_dep ⟨r, bc⟩ := 𝕀.total b c
    obtain_dep ⟨q, ar⟩ := 𝕀.total a r
    refine ⟨q, (dst q).mpr ⟨a, ha, r, (right r).mpr ⟨b, hb, c, hc, bc⟩, ar⟩,
      ⟨a, b, c, l, r, ab, lc, bc, ar⟩, ?_⟩
    rintro q' ⟨a', b', c', l', r', ab', lc', bc', ar'⟩
    obtain ⟨rfl, rfl⟩ := 𝕀.injective lc lc'
    obtain ⟨rfl, rfl⟩ := 𝕀.injective ab ab'
    exact 𝕀.unique ar (𝕀.unique bc bc' ▸ ar')
  refine ⟨f,⟨⟨fn,?_⟩,?_⟩,law⟩
  · intro p p' q pq pq'
    obtain_dep ⟨_,a,b,c,l,r,ab,lc,bc,ar⟩ := (law ..).mp pq
    obtain_dep ⟨_,a',b',c',l',r',ab',lc',bc',ar'⟩ := (law ..).mp pq'
    obtain ⟨rfl,rfl⟩ := 𝕀.injective ar ar'
    obtain ⟨rfl,rfl⟩ := 𝕀.injective bc bc'
    exact 𝕀.unique lc (𝕀.unique ab ab' ▸ lc')
  · intro q hq
    obtain_dep ⟨a,ha,r,hr,ar⟩ := (dst q).mp hq
    obtain_dep ⟨b,hb,c,hc,bc⟩ := (right r).mp hr
    obtain_dep ⟨l,ab⟩ := 𝕀.total a b
    obtain_dep ⟨p,lc⟩ := 𝕀.total l c
    have hp := (src p).mpr ⟨l,(left l).mpr ⟨a,ha,b,hb,ab⟩,c,hc,lc⟩
    exact ⟨p,hp,(law ..).mpr ⟨hp,a,b,c,l,r,ab,lc,bc,ar⟩⟩

/-- 笛卡尔积满足标准重括号等势。 -/
theoremₛ equinumerous_associatedCartesianProduct
    .. (hZF)
    {𝒞} (𝕀)
    {left middle right leftProduct source rightProduct target}
    (hLeftProduct : ℳ.IsCartesianProduct 𝕀 leftProduct left middle)
    (hSource : ℳ.IsCartesianProduct 𝕀 source leftProduct right)
    (hRightProduct : ℳ.IsCartesianProduct 𝕀 rightProduct middle right)
    (hTarget : ℳ.IsCartesianProduct 𝕀 target left rightProduct) :
    ℳ.Equinumerous 𝕀 source target := by
  balance via [exists_associatedCartesianProduct_l hZF 𝕀 hLeftProduct hSource hRightProduct hTarget]

/-- 带标签不交并满足标准重括号等势。 -/
theoremₛ equinumerous_associatedTaggedUnion
    .. (hZF)
    {𝒞} (𝕀)
    {leftTag rightTag left middle right leftMiddle source middleRight target} (hTags : leftTag ≠ rightTag) (hLeftMiddle :
      ℳ.IsTaggedUnion 𝕀
        leftMiddle leftTag rightTag left middle) (hSource :
      ℳ.IsTaggedUnion 𝕀
        source leftTag rightTag leftMiddle right) (hMiddleRight :
      ℳ.IsTaggedUnion 𝕀
        middleRight leftTag rightTag middle right) (hTarget :
      ℳ.IsTaggedUnion 𝕀
        target leftTag rightTag left middleRight) :
    ℳ.Equinumerous 𝕀 source target := by
  obtain_dep ⟨leftCopy, middleCopy, hLeftCopy, hMiddleCopy, _, hLeftMiddleUnion⟩ := hLeftMiddle
  obtain_dep ⟨sourceLeft, sourceRight, hSourceLeft, hSourceRight, _, hSourceUnion⟩ := hSource
  obtain_dep ⟨middleCopy', rightCopy, hMiddleCopy', hRightCopy, _, hMiddleRightUnion⟩ := hMiddleRight
  obtain_dep ⟨targetLeft, targetRight, hTargetLeft, hTargetRight, _, hTargetUnion⟩ := hTarget
  let env : Env ℳ 2 := ⟨Fin.cases leftTag <| Fin.cases rightTag Fin.elim0,
    fun _ => Classical.choice ℳ.nonempty⟩
  have sat := Definitional.Project.Formula.denote_associateTaggedUnionValue_iff 𝕀 env
  letₛ (point) f := ⟪input ∈ source ↦ output ∈ target | sat(input, output)⟫ using 𝕀 with fn, law
  case value =>
    intro input hInput
    rcases (hSourceUnion input).mp hInput with hInLeft | hInRight
    · obtain_dep ⟨inner, hInner, hInCode⟩ := (hSourceLeft input).mp hInLeft
      rcases (hLeftMiddleUnion inner).mp hInner with hInL | hInM
      · obtain_dep ⟨val, hVal, hInnerCode⟩ := (hLeftCopy inner).mp hInL
        obtain_dep ⟨output, hOutCode⟩ := 𝕀.total leftTag val
        refine ⟨output, (hTargetUnion output).mpr <| Or.inl <| (hTargetLeft output).mpr ⟨val, hVal, hOutCode⟩,
          Or.inl ⟨inner, val, hInCode, hInnerCode, hOutCode⟩, ?_⟩
        rintro output' (⟨i', v', hi', hvi', ho'⟩ | ⟨i', _, _, hi', hvi', _, _⟩ | ⟨_, _, hi', _, _⟩)
        · obtain ⟨_, rfl⟩ := 𝕀.injective hInCode hi'
          obtain ⟨_, rfl⟩ := 𝕀.injective hInnerCode hvi'
          exact 𝕀.unique hOutCode ho'
        · obtain ⟨_, rfl⟩ := 𝕀.injective hInCode hi'
          exact absurd (𝕀.injective hInnerCode hvi').1 hTags
        · exact absurd (𝕀.injective hInCode hi').1 hTags
      · obtain_dep ⟨val, hVal, hInnerCode⟩ := (hMiddleCopy inner).mp hInM
        obtain_dep ⟨innerOut, hInnerOut⟩ := 𝕀.total leftTag val
        obtain_dep ⟨output, hOutCode⟩ := 𝕀.total rightTag innerOut
        refine ⟨output, (hTargetUnion output).mpr <| Or.inr <| (hTargetRight output).mpr
          ⟨innerOut, (hMiddleRightUnion innerOut).mpr <| Or.inl <| (hMiddleCopy' innerOut).mpr
            ⟨val, hVal, hInnerOut⟩, hOutCode⟩,
          Or.inr <| Or.inl ⟨inner, val, innerOut, hInCode, hInnerCode, hInnerOut, hOutCode⟩, ?_⟩
        rintro output' (⟨i', _, hi', hvi', _⟩ | ⟨i', v', io', hi', hvi', hio', ho'⟩ | ⟨_, _, hi', _, _⟩)
        · obtain ⟨_, rfl⟩ := 𝕀.injective hInCode hi'
          exact absurd (𝕀.injective hvi' hInnerCode).1 hTags
        · obtain ⟨_, rfl⟩ := 𝕀.injective hInCode hi'
          obtain ⟨_, rfl⟩ := 𝕀.injective hInnerCode hvi'
          obtain rfl := 𝕀.unique hInnerOut hio'
          exact 𝕀.unique hOutCode ho'
        · exact absurd (𝕀.injective hInCode hi').1 hTags
    · obtain_dep ⟨val, hVal, hInCode⟩ := (hSourceRight input).mp hInRight
      obtain_dep ⟨innerOut, hInnerOut⟩ := 𝕀.total rightTag val
      obtain_dep ⟨output, hOutCode⟩ := 𝕀.total rightTag innerOut
      refine ⟨output, (hTargetUnion output).mpr <| Or.inr <| (hTargetRight output).mpr
        ⟨innerOut, (hMiddleRightUnion innerOut).mpr <| Or.inr <| (hRightCopy innerOut).mpr
          ⟨val, hVal, hInnerOut⟩, hOutCode⟩,
        Or.inr <| Or.inr ⟨val, innerOut, hInCode, hInnerOut, hOutCode⟩, ?_⟩
      rintro output' (⟨_, _, hi', _, _⟩ | ⟨_, _, _, hi', _, _, _⟩ | ⟨v', io', hi', hio', ho'⟩)
      · exact absurd (𝕀.injective hi' hInCode).1 hTags
      · exact absurd (𝕀.injective hi' hInCode).1 hTags
      · obtain ⟨_, rfl⟩ := 𝕀.injective hInCode hi'
        obtain rfl := 𝕀.unique hInnerOut hio'
        exact 𝕀.unique hOutCode ho'
  refine ⟨f, ⟨fn, ?_⟩, ?_⟩
  · intro first second output hFirst hSecond
    obtain_dep ⟨_, hF⟩ := (law first output).mp hFirst
    obtain_dep ⟨_, hS⟩ := (law second output).mp hSecond
    rcases hF with ⟨i1, v1, hi1, hv1, ho1⟩ | ⟨i1, v1, io1, hi1, hv1, hio1, ho1⟩ | ⟨v1, io1, hi1, hio1, ho1⟩ <;>
      rcases hS with ⟨i2, v2, hi2, hv2, ho2⟩ | ⟨i2, v2, io2, hi2, hv2, hio2, ho2⟩ | ⟨v2, io2, hi2, hio2, ho2⟩
    · obtain ⟨_, rfl⟩ := 𝕀.injective ho1 ho2
      obtain rfl := 𝕀.unique hv1 hv2
      exact 𝕀.unique hi1 hi2
    · exact absurd (𝕀.injective ho1 ho2).1 hTags
    · exact absurd (𝕀.injective ho1 ho2).1 hTags
    · exact absurd (𝕀.injective ho2 ho1).1 hTags
    · obtain ⟨_, rfl⟩ := 𝕀.injective ho1 ho2
      obtain ⟨_, rfl⟩ := 𝕀.injective hio1 hio2
      obtain rfl := 𝕀.unique hv1 hv2
      exact 𝕀.unique hi1 hi2
    · obtain ⟨_, rfl⟩ := 𝕀.injective ho1 ho2
      exact absurd (𝕀.injective hio1 hio2).1 hTags
    · exact absurd (𝕀.injective ho2 ho1).1 hTags
    · obtain ⟨_, rfl⟩ := 𝕀.injective ho1 ho2
      exact absurd (𝕀.injective hio2 hio1).1 hTags
    · obtain ⟨_, rfl⟩ := 𝕀.injective ho1 ho2
      obtain ⟨_, rfl⟩ := 𝕀.injective hio1 hio2
      exact 𝕀.unique hi1 hi2
  · intro output hOutput
    rcases (hTargetUnion output).mp hOutput with hOutL | hOutR
    · obtain_dep ⟨val, hVal, hOutCode⟩ := (hTargetLeft output).mp hOutL
      obtain_dep ⟨inner, hInnerCode⟩ := 𝕀.total leftTag val
      obtain_dep ⟨input, hInCode⟩ := 𝕀.total leftTag inner
      have hIn := (hSourceUnion input).mpr <| Or.inl <| (hSourceLeft input).mpr
        ⟨inner, (hLeftMiddleUnion inner).mpr <| Or.inl <| (hLeftCopy inner).mpr ⟨val, hVal, hInnerCode⟩, hInCode⟩
      exact ⟨input, hIn, (law input output).mpr ⟨hIn, Or.inl ⟨inner, val, hInCode, hInnerCode, hOutCode⟩⟩⟩
    · obtain_dep ⟨innerOut, hInnerOut, hOutCode⟩ := (hTargetRight output).mp hOutR
      rcases (hMiddleRightUnion innerOut).mp hInnerOut with hMid | hRight
      · obtain_dep ⟨val, hVal, hInnerOutCode⟩ := (hMiddleCopy' innerOut).mp hMid
        obtain_dep ⟨inner, hInnerCode⟩ := 𝕀.total rightTag val
        obtain_dep ⟨input, hInCode⟩ := 𝕀.total leftTag inner
        have hIn := (hSourceUnion input).mpr <| Or.inl <| (hSourceLeft input).mpr
          ⟨inner, (hLeftMiddleUnion inner).mpr <| Or.inr <| (hMiddleCopy inner).mpr ⟨val, hVal, hInnerCode⟩, hInCode⟩
        exact ⟨input, hIn, (law input output).mpr
          ⟨hIn, Or.inr <| Or.inl ⟨inner, val, innerOut, hInCode, hInnerCode, hInnerOutCode, hOutCode⟩⟩⟩
      · obtain_dep ⟨val, hVal, hInnerOutCode⟩ := (hRightCopy innerOut).mp hRight
        obtain_dep ⟨input, hInCode⟩ := 𝕀.total rightTag val
        have hIn := (hSourceUnion input).mpr <| Or.inr <| (hSourceRight input).mpr ⟨val, hVal, hInCode⟩
        exact ⟨input, hIn, (law input output).mpr
          ⟨hIn, Or.inr <| Or.inr ⟨val, innerOut, hInCode, hInnerOutCode, hOutCode⟩⟩⟩
end ZF
end SetTheory
end YesMetaZFC
