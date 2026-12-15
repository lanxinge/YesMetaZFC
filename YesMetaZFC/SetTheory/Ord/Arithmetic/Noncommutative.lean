import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.Ord.Arithmetic.Algebra
import YesMetaZFC.Tactic.Witness.Standard
import YesMetaZFC.Tactic.Witness.Let
/-!
# 序数加法与乘法的非交换性实例
本文件形式化文献中的两个标准实例：
* `1 + ω = ω`，而 `ω + 1` 是 `ω` 的后继；
* `2 * ω = ω`，而 `ω * 2 = ω + ω` 且严格大于 `ω`。
有限阶段的计算通过最小归纳集上的可分离性质完成，极限阶段统一消费序数算术的递归
方程。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- `two` 是某个序数一的后继。 -/
noncomputable def IsOrdinalTwo (ℳ : Structure.{u}) (two : ℳ.Domain) : Prop :=
  ∃ one, ℳ.IsOrdinalOne one ∧ ℳ.SuccessorOf two one
namespace IsOrdinalTwo
/-- 序数二确实是序数。 -/
theoremₛ isOrdinal {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP)
    {two : ℳ.Domain} (hTwo : ℳ.IsOrdinalTwo two) :
    ℳ.IsOrdinal two := by
  rcases hTwo with ⟨one, hOne, hSuccessor⟩
  balance [KP.successor_isOrdinal, KP.ordinalOne_isOrdinal]
/-- 序数二非空。 -/
theoremₛ nonempty .. (hTwo) :
    ∃ value, ℳ.mem value two := by
  obtain_dep ⟨one, _, hSuccessor⟩ := hTwo
  exact ⟨one, hSuccessor.predecessor_mem⟩
end IsOrdinalTwo
end Structure
namespace KP
/-- KP 中存在序数二。 -/
theoremₛ exists_ordinalTwo {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP) :
    ∃ two, ℳ.IsOrdinalTwo two := by
  obtain_dep ⟨one, hOne⟩ := exists_ordinalOne hKP
  letₛ two := ⟪succₛ(one)⟫ with hSuccessor
  exact ⟨two, one, hOne, hSuccessor⟩
end KP
namespace ZF
/-- 序数不可能同时互属（避免 `α ∈ β ∈ α` 矛盾）。 -/
private theorem ordinal_not_mem_cycle {ℳ : Structure.{u}} {α β : ℳ.Domain}
    (hα : ℳ.IsOrdinal α) (hαβ : ℳ.mem α β) (hβα : ℳ.mem β α) : False :=
  have hSelf := hα.transitive β hβα α hαβ
  hα.wellOrder.linear.irrefl α hSelf hSelf
/-- 加一等价于取集合后继。 -/
theoremₛ ordinalAddition_one_iff
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sum left one : ℳ.Domain} (hOne : ℳ.IsOrdinalOne one) :
    ℳ.IsOrdinalAddition 𝕀 sum left one ↔
      ℳ.SuccessorOf sum left := by
  obtain_dep ⟨zero, hZero, hSuccessor⟩ := hOne
  rw [ordinalAddition_successor_iff hZF 𝕀 (Structure.IsOrdinal.of_no_members hZero) hSuccessor]
  constructor
  · rintro ⟨previous, hPrevious, hSum⟩
    have hPreviousEq := (ordinalAddition_zero_iff hZF 𝕀 hZero).mp hPrevious
    simpa [hPreviousEq] using hSum
  · intro hSum
    exact ⟨left, (ordinalAddition_zero_iff hZF 𝕀 hZero).mpr rfl, hSum⟩
/-- 加二等价于连续取两次集合后继。 -/
theoremₛ ordinalAddition_two_iff
    .. (hZF)
    {𝒞} (𝕀)
    {sum left two} (hTwo : ℳ.IsOrdinalTwo two) :
    ℳ.IsOrdinalAddition 𝕀 sum left two ↔
      ∃ middle,
        ℳ.SuccessorOf middle left ∧
          ℳ.SuccessorOf sum middle := by
  obtain_dep ⟨one, hOne, hTwoSuccessor⟩ := hTwo
  rw [ordinalAddition_successor_iff hZF 𝕀 (KP.ordinalOne_isOrdinal (ZF.modelsKP hZF) hOne) hTwoSuccessor]
  simp only [ordinalAddition_one_iff hZF 𝕀 hOne]
/-- 对每个 `n ∈ ω`，`one + n` 都是 `n` 的后继。 -/
theoremₛ ordinalAddition_one_isSuccessor_on_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω one} (hω : ℳ.IsOmega ω) (hOne) :
    ∀ α, ℳ.mem α ω →
      ∀ sum,
        ℳ.IsOrdinalAddition 𝕀 sum one α →
          ℳ.SuccessorOf sum α := by
  apply hω.induction (fun α => ∀ sum,
        ℳ.IsOrdinalAddition 𝕀 sum one α →
          ℳ.SuccessorOf sum α)
  · letₛ D := ⟪x ∈ ω |
      ∀ s, ordAdd(s, one, x) →
        Definitional.Project.Formula.satisfies_isSuccessor_iff(s, x)⟫ using 𝕀 with hD
    exact ⟨D, hD⟩
  · intro empty hEmpty sum hSum
    have hSumEq := (ordinalAddition_zero_iff hZF 𝕀 hEmpty).mp hSum
    obtain_dep ⟨oneZero, hOneZero, hOneSuccessor⟩ := hOne
    have hZeroEq : oneZero = empty := by balance [hZF.1.eq_of_empty_l]
    simpa [hSumEq, hZeroEq] using hOneSuccessor
  · intro predecessor hPredecessorOmega hPredecessorProperty
      successor hSuccessor sum hSum
    have hPredecessorOrdinal := hω.members_areOrdinals (ZF.modelsKP hZF) predecessor hPredecessorOmega
    obtain_dep ⟨previous, hPrevious, hSumSuccessor⟩ :=
      (ordinalAddition_successor_iff hZF 𝕀 hPredecessorOrdinal hSuccessor).mp hSum
    have hPreviousSuccessor := hPredecessorProperty previous hPrevious
    have hPreviousEq := Structure.SuccessorOf.eq hZF.1 hPreviousSuccessor hSuccessor
    simpa [hPreviousEq] using hSumSuccessor
/-- `one + ω = ω`。 -/
theoremₛ ordinalAddition_one_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω one sum} (hω hOne) (hSum : ℳ.IsOrdinalAddition 𝕀 sum one ω) :
    sum = ω := by
  have hFinite := ordinalAddition_one_isSuccessor_on_omega hZF 𝕀 hω hOne
  obtain_dep ⟨range, hRange, hUnion⟩ :=
    (ordinalAddition_limit_iff hZF 𝕀 (hω.isLimitOrdinal (ZF.modelsKP hZF))).mp hSum
  apply hZF.1.eq_of_same_members
  intro value
  constructor
  · intro hValue
    obtain_dep ⟨rangeValue, hRangeValue, hValueRange⟩ := (hUnion value).mp hValue
    obtain_dep ⟨index, hIndex, hIndexValue⟩ := (hRange rangeValue).mp hRangeValue
    have hRangeSuccessor := hFinite index hIndex rangeValue hIndexValue
    obtain_dep ⟨successor, hSuccessor, hSuccessorOmega⟩ := hω.1.2 index hIndex
    have hRangeEq : rangeValue = successor := by balance [Structure.SuccessorOf.eq, hZF.1]
    subst rangeValue
    exact (hω.transitive (ZF.modelsKP hZF)) successor hSuccessorOmega value hValueRange
  · intro hValue
    obtain_dep ⟨successor, hSuccessorValue, _⟩ :=
      ordinalAddition_existsUnique hZF 𝕀 one (hω.members_areOrdinals (ZF.modelsKP hZF) value hValue)
    have hSuccessor := hFinite value hValue successor hSuccessorValue
    exact (hUnion value).mpr
      ⟨successor, (hRange successor).mpr ⟨value, hValue, hSuccessorValue⟩, hSuccessor.predecessor_mem⟩
/-- `ω + one` 是 `ω` 的后继，因此不等于 `ω`。 -/
theoremₛ ordinalAddition_omega_one_ne_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω one sum} (hω hOne) (hSum : ℳ.IsOrdinalAddition 𝕀 sum ω one) :
    sum ≠ ω := by
  have hSuccessor := (ordinalAddition_one_iff hZF 𝕀 hOne).mp hSum
  intro hEq
  subst sum
  have hSelf := hSuccessor.predecessor_mem
  exact (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.irrefl ω hSelf hSelf
/-- 加法在 `one` 与 `ω` 上不交换。 -/
theoremₛ ordinalAddition_not_commutative_at_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω one onePlusOmega omegaPlusOne} (hω hOne) (hOnePlusOmega :
      ℳ.IsOrdinalAddition 𝕀 onePlusOmega one ω) (hωPlusOne :
      ℳ.IsOrdinalAddition 𝕀 omegaPlusOne ω one) :
    onePlusOmega = ω ∧ omegaPlusOne ≠ ω :=
  ⟨ordinalAddition_one_omega hZF 𝕀 hω hOne hOnePlusOmega,
    ordinalAddition_omega_one_ne_omega hZF 𝕀 hω hOne hωPlusOne⟩
/--
`two * n` 的有限阶段值仍在 `ω` 中，并且不小于输入 `n`。
-/
theoremₛ ordinalMultiplication_two_bounded_on_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω two} (hω hTwo) :
    ∀ α, ℳ.mem α ω →
      ∀ product,
        ℳ.IsOrdinalMultiplication 𝕀
            product two α →
          ℳ.mem product ω ∧ (ℳ.SameMembers α product ∨
              ℳ.mem α product) := by
  have hTwoOrdinal := hTwo.isOrdinal (ZF.modelsKP hZF)
  have succ_mem_omega {a b : ℳ.Domain} (ha : ℳ.mem a ω) (hb : ℳ.SuccessorOf b a) :
      ℳ.mem b ω := by
    obtain_dep ⟨selected, hSelectedSuccessor, hSelectedOmega⟩ := hω.1.2 a ha
    have hSelectedEq := Structure.SuccessorOf.eq hZF.1 hSelectedSuccessor hb
    simpa [hSelectedEq] using hSelectedOmega
  apply hω.induction (fun α => ∀ product,
        ℳ.IsOrdinalMultiplication 𝕀
            product two α →
          ℳ.mem product ω ∧ (ℳ.SameMembers α product ∨
              ℳ.mem α product))
  · letₛ closed := ⟪x ∈ ω |
      ∀ product, ordMul(product, two, x) →
        product ∈ ω ∧ (x = product ∨ x ∈ product)⟫ using 𝕀 with hClosed
    refine ⟨closed, fun α => (hClosed α).trans <| and_congr_right fun _ =>
      forall₂_congr fun product _ => and_congr_right fun _ =>
        or_congr_left ⟨fun h _ => h ▸ Iff.rfl, hZF.1.eq_of_same_members α product⟩⟩
  · intro empty hEmpty product hProduct
    have hProductEmpty := (ordinalMultiplication_zero_iff hZF 𝕀 hTwoOrdinal hEmpty).mp hProduct
    refine ⟨hω.empty_mem_l hZF.1 hProductEmpty, Or.inl ?_⟩
    intro value
    balance [iff_of_false, hEmpty, hProductEmpty]
  · intro predecessor hPredecessor hPrevious successor hSuccessor product hProduct
    have hPredecessorOrdinal := hω.members_areOrdinals (ZF.modelsKP hZF) predecessor hPredecessor
    have hSuccessorOrdinal := KP.successor_isOrdinal (ZF.modelsKP hZF) hPredecessorOrdinal hSuccessor
    obtain_dep ⟨previous, hPreviousValue, hProductAddition⟩ :=
      (ordinalMultiplication_successor_iff hZF 𝕀 hTwoOrdinal hPredecessorOrdinal hSuccessor).mp hProduct
    have hPreviousData := hPrevious previous hPreviousValue
    obtain_dep ⟨middle, hMiddleSuccessor, hProductSuccessor⟩ :=
      (ordinalAddition_two_iff hZF 𝕀 hTwo).mp hProductAddition
    have hMiddleOmega := succ_mem_omega hPreviousData.1 hMiddleSuccessor
    have hProductOmega := succ_mem_omega hMiddleOmega hProductSuccessor
    refine ⟨hProductOmega, Or.inr ?_⟩
    have hProductOrdinal := ordinalMultiplication_isOrdinal hZF 𝕀 hTwoOrdinal hSuccessorOrdinal hProduct
    have hMiddleMemProduct := hProductSuccessor.predecessor_mem
    have hPreviousMemMiddle := hMiddleSuccessor.predecessor_mem
    have hPreviousMemProduct : ℳ.mem previous product := by balance [hProductOrdinal.transitive]
    rcases hPreviousData.2 with hSame | hPredecessorPrevious
    · have hPredecessorEq := hZF.1.eq_of_same_members predecessor previous hSame
      subst previous
      have hSuccessorEq := Structure.SuccessorOf.eq hZF.1 hSuccessor hMiddleSuccessor
      simpa [hSuccessorEq] using hMiddleMemProduct
    · have hPreviousOrdinal := hω.members_areOrdinals (ZF.modelsKP hZF) previous hPreviousData.1
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hSuccessorOrdinal hPreviousOrdinal with
        hEq | hSuccessorPrevious | hPreviousSuccessor
      · simpa [hEq] using hPreviousMemProduct
      · balance [hProductOrdinal.transitive]
      · rcases (hSuccessor previous).mp hPreviousSuccessor with hPreviousPredecessor | hSame
        · exact False.elim <| ordinal_not_mem_cycle hPreviousOrdinal hPreviousPredecessor hPredecessorPrevious
        · have hEq := hZF.1.eq_of_same_members previous predecessor hSame
          subst previous
          exact False.elim <|
            hPredecessorOrdinal.wellOrder.linear.irrefl predecessor hPredecessorPrevious hPredecessorPrevious
/-- `two * ω = ω`。 -/
theoremₛ ordinalMultiplication_two_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω two product} (hω hTwo) (hProduct :
      ℳ.IsOrdinalMultiplication 𝕀 product two ω) :
    product = ω := by
  have hTwoOrdinal := hTwo.isOrdinal (ZF.modelsKP hZF)
  have hFinite := ordinalMultiplication_two_bounded_on_omega hZF 𝕀 hω hTwo
  obtain_dep ⟨range, hRange, hUnion⟩ :=
    (ordinalMultiplication_limit_iff hZF 𝕀 hTwoOrdinal (hω.isLimitOrdinal (ZF.modelsKP hZF))).mp hProduct
  apply hZF.1.eq_of_same_members
  intro value
  constructor
  · intro hValue
    obtain_dep ⟨rangeValue, hRangeValue, hValueRange⟩ := (hUnion value).mp hValue
    obtain_dep ⟨index, hIndex, hIndexValue⟩ := (hRange rangeValue).mp hRangeValue
    have hRangeOmega := (hFinite index hIndex rangeValue hIndexValue).1
    exact (hω.transitive (ZF.modelsKP hZF)) rangeValue hRangeOmega value hValueRange
  · intro hValue
    obtain_dep ⟨successor, hSuccessor, hSuccessorOmega⟩ := hω.1.2 value hValue
    have hSuccessorOrdinal :=
      KP.successor_isOrdinal (ZF.modelsKP hZF) (hω.members_areOrdinals (ZF.modelsKP hZF) value hValue) hSuccessor
    obtain_dep ⟨successorValue, hSuccessorValue, _⟩ :=
      ordinalMultiplication_existsUnique hZF 𝕀 two hSuccessorOrdinal
    have hSuccessorData := hFinite successor hSuccessorOmega successorValue hSuccessorValue
    have hValueSuccessor := hSuccessor.predecessor_mem
    have hValueSuccessorValue : ℳ.mem value successorValue := by
      rcases hSuccessorData.2 with hSame | hMember
      · balance [Iff.mp, hSame]
      · exact (ordinalMultiplication_isOrdinal hZF 𝕀 hTwoOrdinal hSuccessorOrdinal hSuccessorValue).transitive
          successor hMember value hValueSuccessor
    exact (hUnion value).mpr
      ⟨successorValue, (hRange successorValue).mpr ⟨successor, hSuccessorOmega, hSuccessorValue⟩,
        hValueSuccessorValue⟩
/-- `ω + ω` 严格大于 `ω`。 -/
theoremₛ ordinalAddition_omega_self_ne_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω sum} (hω) (hSum :
      ℳ.IsOrdinalAddition 𝕀 sum ω ω) :
    sum ≠ ω := by
  obtain_dep ⟨zero, hZero, hZeroOmega⟩ := hω.1.1
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  have hωPlusZero : ℳ.IsOrdinalAddition 𝕀 ω ω zero := (ordinalAddition_zero_iff hZF 𝕀 hZero).mpr rfl
  have hωMemSum := ordinalAddition_isIncreasingOnOrdinals hZF 𝕀 hωOrdinal
    zero ω (Structure.IsOrdinal.of_no_members hZero) hωOrdinal hZeroOmega ω sum hωPlusZero hSum
  intro hEq
  subst sum
  balance [hωOrdinal.wellOrder.linear.irrefl]
/-- `ω * two = ω + ω`。 -/
theoremₛ ordinalMultiplication_omega_two_eq_addition
    {ℳ} (hZF)
    {𝒞} (𝕀)
    {ω two product sum} (hω hTwo) (hProduct :
      ℳ.IsOrdinalMultiplication 𝕀 product ω two) (hSum) :
    product = sum := by
  obtain_dep ⟨one, hOne, hTwoSuccessor⟩ := hTwo
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  obtain_dep ⟨omegaTimesOne, hωTimesOne, hProductAddition⟩ :=
    (ordinalMultiplication_successor_iff hZF 𝕀 hωOrdinal (KP.ordinalOne_isOrdinal (ZF.modelsKP hZF) hOne)
      hTwoSuccessor).mp hProduct
  obtain_dep ⟨zero, hZero, hOneSuccessor⟩ := hOne
  obtain_dep ⟨omegaTimesZero, hωTimesZero, hωTimesOneAddition⟩ :=
    (ordinalMultiplication_successor_iff hZF 𝕀 hωOrdinal (Structure.IsOrdinal.of_no_members hZero)
      hOneSuccessor).mp hωTimesOne
  have hωTimesZeroEmpty := (ordinalMultiplication_zero_iff hZF 𝕀 hωOrdinal hZero).mp hωTimesZero
  have hωTimesOneEq : omegaTimesOne = ω := by balance [ordinalAddition_empty_left]
  subst omegaTimesOne
  obtain_dep ⟨_, _, hUnique⟩ := ordinalAddition_existsUnique hZF 𝕀 ω hωOrdinal
  balance [Eq.trans, hUnique, (hUnique sum hSum).symm]
/-- 乘法在 `two` 与 `ω` 上不交换。 -/
theoremₛ ordinalMultiplication_not_commutative_at_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω two twoTimesOmega omegaTimesTwo omegaPlusOmega} (hω hTwo) (hTwoTimesOmega :
      ℳ.IsOrdinalMultiplication 𝕀
        twoTimesOmega two ω) (hωTimesTwo :
      ℳ.IsOrdinalMultiplication 𝕀
        omegaTimesTwo ω two) (hωPlusOmega :
      ℳ.IsOrdinalAddition 𝕀
        omegaPlusOmega ω ω) :
    twoTimesOmega = ω ∧
      omegaTimesTwo = omegaPlusOmega ∧
        omegaPlusOmega ≠ ω :=
  ⟨ordinalMultiplication_two_omega hZF 𝕀 hω hTwo hTwoTimesOmega,
    ordinalMultiplication_omega_two_eq_addition hZF 𝕀 hω hTwo hωTimesTwo hωPlusOmega,
    ordinalAddition_omega_self_ne_omega hZF 𝕀 hω hωPlusOmega⟩
/-- ZF 模型中实际存在一个见证加法不交换的 `one` 与 `ω` 实例。 -/
theoremₛ exists_ordinalAddition_noncommutative
    .. (hZF) (𝕀) :
    ∃ ω one onePlusOmega omegaPlusOne,
      ℳ.IsOmega ω ∧
        ℳ.IsOrdinalOne one ∧
          ℳ.IsOrdinalAddition 𝕀
            onePlusOmega one ω ∧
          ℳ.IsOrdinalAddition 𝕀
            omegaPlusOne ω one ∧
          onePlusOmega = ω ∧
            omegaPlusOne ≠ ω := by
  letₛ ω := ⟪ωₛ[ℳ]⟫ with hω
  obtain_dep ⟨one, hOne⟩ := KP.exists_ordinalOne (ZF.modelsKP hZF)
  obtain_dep ⟨onePlusOmega, hOnePlusOmega, _⟩ :=
    ordinalAddition_existsUnique hZF 𝕀 one (hω.isOrdinal (ZF.modelsKP hZF))
  obtain_dep ⟨omegaPlusOne, hωPlusOne, _⟩ :=
    ordinalAddition_existsUnique hZF 𝕀 ω (KP.ordinalOne_isOrdinal (ZF.modelsKP hZF) hOne)
  have hNoncommutative := ordinalAddition_not_commutative_at_omega hZF 𝕀 hω hOne hOnePlusOmega hωPlusOne
  exact_pack ⟨ω, one, onePlusOmega, omegaPlusOne, hω, hOne, hOnePlusOmega, hωPlusOne,
    hNoncommutative.1, hNoncommutative.2⟩
/-- ZF 模型中实际存在一个见证乘法不交换的 `two` 与 `ω` 实例。 -/
theoremₛ exists_ordinalMultiplication_noncommutative
    .. (hZF) (𝕀) :
    ∃ ω two twoTimesOmega omegaTimesTwo omegaPlusOmega,
      ℳ.IsOmega ω ∧
        ℳ.IsOrdinalTwo two ∧
          ℳ.IsOrdinalMultiplication 𝕀
            twoTimesOmega two ω ∧
          ℳ.IsOrdinalMultiplication 𝕀
            omegaTimesTwo ω two ∧
          ℳ.IsOrdinalAddition 𝕀
            omegaPlusOmega ω ω ∧
          twoTimesOmega = ω ∧
            omegaTimesTwo = omegaPlusOmega ∧
              omegaPlusOmega ≠ ω := by
  letₛ ω := ⟪ωₛ[ℳ]⟫ with hω
  obtain_dep ⟨two, hTwo⟩ := KP.exists_ordinalTwo (ZF.modelsKP hZF)
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  have hTwoOrdinal := hTwo.isOrdinal (ZF.modelsKP hZF)
  obtain_dep ⟨twoTimesOmega, hTwoTimesOmega, _⟩ := ordinalMultiplication_existsUnique hZF 𝕀 two hωOrdinal
  obtain_dep ⟨omegaTimesTwo, hωTimesTwo, _⟩ := ordinalMultiplication_existsUnique hZF 𝕀 ω hTwoOrdinal
  obtain_dep ⟨omegaPlusOmega, hωPlusOmega, _⟩ := ordinalAddition_existsUnique hZF 𝕀 ω hωOrdinal
  have hNoncommutative :=
    ordinalMultiplication_not_commutative_at_omega hZF 𝕀 hω hTwo hTwoTimesOmega hωTimesTwo hωPlusOmega
  exact_pack ⟨ω, two, twoTimesOmega, omegaTimesTwo, omegaPlusOmega, hω, hTwo,
    hTwoTimesOmega, hωTimesTwo, hωPlusOmega,
    hNoncommutative.1, hNoncommutative.2.1, hNoncommutative.2.2⟩
end ZF
end SetTheory
end YesMetaZFC
