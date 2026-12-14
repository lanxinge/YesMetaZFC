import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength
import YesMetaZFC.SetTheory.Card.Arithmetic.Exponentiation
import YesMetaZFC.SetTheory.Separation
/-!
# 共尾度指数的严格下界
本层形式化定理 3.11。核心是模型内部对角化：给定一个以 `κ` 为定义域、取值于
`cf(κ) → κ` 函数空间的函数族，在每个坐标只观察共尾序列给出的一个严格较小初段，
并选择该初段尚未使用的最小值。所得函数不属于原函数族的值域。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Definitional
namespace Project
namespace BinarySchema
/--
在坐标 `index` 处，选择由共尾序列给出的初段尚未被函数族使用的最小 `κ` 成员。
-/
private noncomputable def leastUnusedDiagonalValue (𝒞 : OrderedPairConvention) : BinarySchema 3 where
  code := closedₛ .existsE <|
    .conj (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 0) (.bound 3)) <|
    .conj (.mem (.bound 1) (.bound 5)) <|
    .conj (.neg <| .existsE <|
        .conj (.mem (.bound 0) (.bound 1)) <|
          .existsE <| .conj (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 6)) (Formula.orderedPairMem 𝒞 (.bound 4) (.bound 3) (.bound 0))) <|
      Formula.forallMem (.bound 1) <|
        .existsE <|
          .conj (.mem (.bound 0) (.bound 2)) <|
            .existsE <| .conj (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 7)) (Formula.orderedPairMem 𝒞 (.bound 5) (.bound 2) (.bound 0))
end BinarySchema
namespace Formula
/-- 最小未用对角值模式的纸面解释。 -/
private theoremₛ denote_leastUnusedDiagonalValue_iff
    {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (env : Env ℳ 3) (index output : ℳ.Domain) :
    (BinarySchema.leastUnusedDiagonalValue 𝒞).denote
        env index output ↔
      ∃ stage,
        ℳ.PairMember 𝕀 index stage (env.bound 0) ∧
          ℳ.mem output (env.bound 2) ∧ (¬ ∃ row,
              ℳ.mem row stage ∧
                ∃ function,
                  ℳ.PairMember 𝕀 row function (env.bound 1) ∧
                    ℳ.PairMember 𝕀 index output function) ∧
              ∀ earlier, ℳ.mem earlier output →
                ∃ row,
                  ℳ.mem row stage ∧
                    ∃ function,
                      ℳ.PairMember 𝕀 row function (env.bound 1) ∧
                        ℳ.PairMember 𝕀 index earlier function := by
  simp only [BinarySchema.leastUnusedDiagonalValue,
    schema_eval, satisfies_exists_iff,
    satisfies_conj_iff, satisfies_neg_iff,
    satisfies_forallMem_iff, satisfies_mem_iff,
    satisfies_orderedPairMem_iff 𝕀,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push, Term.eval_bound_five_push,
    Term.eval_bound_six_push, Term.eval_bound_seven_push]
  rfl
end Formula
end Project
end Definitional
namespace Structure.IsCofinalOrdinalSequence
/--
给定 `κ` 个 `cf → κ` 函数，构造一个与其中每个函数都不同的模型内部对角函数。
-/
private theoremₛ exists_diagonalFunction
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {cofinalSequence cf κ space enumeration : ℳ.Domain} (hκ : ℳ.IsCardinal 𝕀 κ) (hCofinal :
      ℳ.IsCofinalOrdinalSequence 𝕀
        cofinalSequence cf κ) (hSpace :
      ℳ.IsFunctionSpace 𝕀 space cf κ) (hEnumeration :
      ℳ.IsSetFunctionFromTo 𝕀 enumeration κ space) :
    ∃ diagonal,
      ℳ.IsSetFunctionFromTo 𝕀 diagonal cf κ ∧
        ∀ row function,
          ℳ.mem row κ →
            ℳ.PairMember 𝕀 row function enumeration →
              diagonal ≠ function := by
  obtainₛ diagonal, hDiagonal, hDiagonalPairs := ⟪i ∈ cf ↦ y ∈ κ |
    ∃ s, ⟨i, s⟩[_] ∈ cofinalSequence ∧ y ∈ κ ∧
      (¬ ∃ r ∈ s, ∃ f, ⟨r, f⟩[_] ∈ enumeration ∧ ⟨i, y⟩[_] ∈ f) ∧
      ∀ z ∈ y, ∃ r ∈ s, ∃ f, ⟨r, f⟩[_] ∈ enumeration ∧ ⟨i, z⟩[_] ∈ f⟫ using 𝕀
  case total =>
    intro index hIndex
    rcases hCofinal.isSetFunctionFromTo.2.2 index hIndex with
      ⟨stage, hStageκ, hIndexStage⟩
    have hStageSubset :
        ℳ.MemberSubset stage κ :=
      hκ.1.transitive stage hStageκ
    rcases ZF.exists_functionFamilyEvaluation
        hZF 𝕀 hEnumeration hStageSubset hSpace hIndex with
      ⟨evaluation, hEvaluation, hEvaluationPairs⟩
    rcases ZF.exists_range_of_setFunction
        hZF 𝕀 hEvaluation.1 hEvaluation.2.1 with
      ⟨evaluationRange, hEvaluationRange⟩
    have hNotSurjective :
        ¬ ℳ.IsSetSurjectiveOnto
          𝕀 evaluation stage κ := by
      intro hSurjective
      rcases ZF.exists_rightInverseInjection_of_surjection_from_ordinal
          hZF 𝕀 (hκ.1.mem hStageκ)
          hEvaluation hSurjective with
        ⟨κToStage, hκToStage, _⟩
      rcases ZF.exists_inclusionInjection
          hZF 𝕀 hStageSubset with
        ⟨stageToκ, hStageToκ⟩
      balance [hκ.2, ZF.equinumerous_of_injections]
    have hMissing :
        ∃ value,
          ℳ.mem value κ ∧
            ¬ ℳ.mem value evaluationRange := by
      apply Classical.byContradiction
      intro hNoMissing
      apply hNotSurjective
      intro value hValue
      have hValueRange :
          ℳ.mem value evaluationRange := by
        apply Classical.byContradiction
        intro hNotRange
        exact hNoMissing ⟨value, hValue, hNotRange⟩
      rcases (hEvaluationRange value).mp hValueRange with
        ⟨row, hRowValue⟩
      exact ⟨row,
        hEvaluation.input_mem_of_pairMember hRowValue,
        hRowValue⟩
    rcases KP.difference_exists_d (ZF.modelsKP hZF) evaluationRange κ with
      ⟨unused, hUnused⟩
    have hUnusedSubset :
        ℳ.MemberSubset unused κ := by
      intro value hValue
      exact ((hUnused value).mp hValue).1
    have hUnusedNonempty :
        ∃ value, ℳ.mem value unused := by
      rcases hMissing with
        ⟨value, hValueκ, hValueMissing⟩
      exact ⟨value, (hUnused value).mpr
          ⟨hValueκ, hValueMissing⟩⟩
    rcases hκ.1.least_eq_l hZF.1 hUnusedSubset hUnusedNonempty with
      ⟨least, hLeastUnused, hLeast⟩
    have hLeastData := (hUnused least).mp hLeastUnused
    refine ⟨least, stage, hIndexStage, hLeastData.1, ?_, ?_⟩
    · rintro ⟨row, hRowStage, function,
        hRowFunction, hIndexLeast⟩
      have hEvaluationPair :
          ℳ.PairMember 𝕀 row least evaluation := (hEvaluationPairs row least).mpr
          ⟨hRowStage, function,
            hRowFunction, hIndexLeast⟩
      exact hLeastData.2 <| (hEvaluationRange least).mpr
          ⟨row, hEvaluationPair⟩
    · intro earlier hEarlier
      apply Classical.byContradiction
      intro hEarlierUnused
      have hEarlierκ :
          ℳ.mem earlier κ :=
        hκ.1.transitive least hLeastData.1
          earlier hEarlier
      have hEarlierNotRange :
          ¬ ℳ.mem earlier evaluationRange := by
        intro hEarlierRange
        rcases (hEvaluationRange earlier).mp hEarlierRange with
          ⟨row, hRowEarlier⟩
        have hRowData := (hEvaluationPairs row earlier).mp hRowEarlier
        exact hEarlierUnused
          ⟨row, hRowData.1, hRowData.2⟩
      have hEarlierDifference :
          ℳ.mem earlier unused := (hUnused earlier).mpr
          ⟨hEarlierκ, hEarlierNotRange⟩
      rcases hLeast earlier hEarlierDifference with
        hSame | hLeastEarlier
      · have hEq :=
          hSame
        have hSelf : ℳ.mem least least := by
          simpa [hEq] using hEarlier
        balance [hκ.1.wellOrder.linear.irrefl, hLeastData.1]
      · have hSelf : ℳ.mem least least := (hκ.1.mem hLeastData.1).transitive
            earlier hEarlier least hLeastEarlier
        balance [hκ.1.wellOrder.linear.irrefl, hLeastData.1]
  case unique =>
    rintro i _ x y ⟨a, ia, xκ, miss, earlier⟩ ⟨b, ib, yκ, miss', earlier'⟩
    obtain rfl := hCofinal.isSetFunctionFromTo.1.2 i a b ia ib
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) (hκ.1.mem xκ) (hκ.1.mem yκ) with e | xy | yx
    · exact e
    · exact (miss (earlier' x xy)).elim
    · exact (miss' (earlier y yx)).elim
  case bound => exact fun _ _ _ h => h.elim fun _ g => g.2.1
  refine ⟨diagonal, hDiagonal, ?_⟩
  intro row function hRowκ hRowFunction
  rcases hCofinal.isLimit.2.2 with
    ⟨sequenceRange, hSequenceRange, hSequenceUnion⟩
  rcases (hSequenceUnion row).mp hRowκ with
    ⟨stage, hStageRange, hRowStage⟩
  rcases (hSequenceRange stage).mp hStageRange with
    ⟨index, hIndexStage⟩
  have hIndex :
      ℳ.mem index cf :=
    hCofinal.isSetFunctionFromTo.input_mem_of_pairMember
      hIndexStage
  rcases hDiagonal.2.2 index hIndex with
    ⟨value, _, hIndexValue⟩
  have hValueData := ((hDiagonalPairs index value).mp hIndexValue).2
  rcases hValueData with
    ⟨selectedStage, hIndexSelectedStage, _,
      hValueUnused, _⟩
  have hStageEq :=
    hCofinal.isSetFunctionFromTo.1.2
      index stage selectedStage
      hIndexStage hIndexSelectedStage
  subst selectedStage
  intro hEq
  have hFunctionValue :
      ℳ.PairMember 𝕀 index value function := by
    simpa [hEq] using hIndexValue
  exact hValueUnused
    ⟨row, hRowStage, function,
      hRowFunction, hFunctionValue⟩
/--
任意以 `κ` 为定义域的内部函数族都不能满射到 `cf(κ) → κ` 的函数空间。
-/
theoremₛ not_surjectiveOnto_functionSpace
    .. (hZF) (𝕀) (hκ hCofinal hSpace hEnumeration) :
    ¬ ℳ.IsSetSurjectiveOnto 𝕀 enumeration κ space := by
  intro hSurjective
  rcases hCofinal.exists_diagonalFunction
      hZF 𝕀 hκ hSpace hEnumeration with
    ⟨diagonal, hDiagonal, hDifferent⟩
  have hDiagonalSpace :
      ℳ.mem diagonal space := (hSpace diagonal).mpr hDiagonal
  rcases hSurjective diagonal hDiagonalSpace with
    ⟨row, hRowκ, hRowDiagonal⟩
  exact hDifferent row diagonal hRowκ hRowDiagonal rfl
end Structure.IsCofinalOrdinalSequence
namespace Structure.IsCofinality
/--
定理 3.11：若 `cf` 是基数 `κ` 的共尾度，且 `power = κ ^ cf`，则
`κ < power`。当前 `IsCofinality` 接口已保证目标 `κ` 是极限序数，因而覆盖文献中的
无限性前提。
-/
theoremₛ cardinalLess_exponentiation
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {κ cf power : ℳ.Domain} (hCofinality : ℳ.IsCofinality 𝕀 cf κ) (hκ : ℳ.IsCardinal 𝕀 κ) (hPower :
      ℳ.IsCardinalExponentiation 𝕀 power κ cf) :
    ℳ.CardinalLess 𝕀 κ power := by
  rcases hCofinality.hasCofinalSequence with
    ⟨cofinalSequence, hCofinalSequence⟩
  rcases hPower with
    ⟨baseSet, exponentSet, representedSpace,
      hBase, hExponent, hRepresentedSpace, hPowerCardinal⟩
  obtainₛ space, hSpace := ⟪cf ⟶ κ⟫ using 𝕀
  have hRepresentedToCanonical :=
    ZF.equinumerous_functionSpace hZF 𝕀
      hRepresentedSpace hSpace (hExponent.2.symm hZF 𝕀) (hBase.2.symm hZF 𝕀)
  have hPowerToSpace :
      ℳ.Equinumerous 𝕀 power space :=
    hPowerCardinal.2.trans hZF 𝕀
      hRepresentedToCanonical
  have hCfNonempty :
      ∃ index, ℳ.mem index cf :=
    hCofinalSequence.length_isLimitOrdinal hZF |>.2.1
  rcases ZF.exists_constantFunctionInjection
      hZF 𝕀 hSpace hCfNonempty with
    ⟨κToSpace, hκToSpace⟩
  rcases hPowerToSpace.symm hZF 𝕀 with
    ⟨spaceToPower, hSpaceToPower⟩
  obtainₛ κToPower, hκToPower := ⟪spaceToPower ∘ κToSpace⟫ via hκToSpace, hSpaceToPower.1
  refine ⟨⟨κToPower, hκToPower⟩, ?_⟩
  intro hκPower
  have hκSpace :
      ℳ.Equinumerous 𝕀 κ space :=
    hκPower.trans hZF 𝕀 hPowerToSpace
  rcases hκSpace with
    ⟨enumeration, hEnumeration⟩
  balance [hCofinalSequence.not_surjectiveOnto_functionSpace, hEnumeration.1.1, hEnumeration.2]
end Structure.IsCofinality
end SetTheory
end YesMetaZFC
