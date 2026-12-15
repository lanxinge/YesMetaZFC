import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import YesMetaZFC.SetTheory.Card.CantorBernstein
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.Tactic.Witness.Let
import YesMetaZFC.Tactic.Witness.Maps
/-!
# 共尾序列的复合
本层证明严格或非递减共尾序列可由模型内部函数复合，并由此得到共尾度的幂等性。
复合函数、值域和所有序列值都保留为模型内部集合编码。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure.IsOrdinal
/-- 两个序数互相不大于对方时必然相等。 -/
theoremₛ eq_of_eq_or_mem
    {ℳ : Structure.{u}} {α β : ℳ.Domain} (hα : ℳ.IsOrdinal α)
    (h₁ : α = β ∨ ℳ.mem α β) (h₂ : β = α ∨ ℳ.mem β α) :
    α = β := by
  rcases h₁ with hEq | hαβ
  · exact hEq
  rcases h₂ with hEq | hβα
  · exact hEq.symm
  have hSelf := hα.transitive β hβα α hαβ
  exact (hα.wellOrder.linear.irrefl α hSelf hSelf).elim
end Structure.IsOrdinal
namespace Structure.IsCardinal
/-- 两个基数之间存在模型内部单射时，源基数不大于目标基数。 -/
theoremₛ eq_or_mem_of_cardinalLessOrEqual
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {κ μ : ℳ.Domain} (hκ : ℳ.IsCardinal 𝕀 κ) (hμ : ℳ.IsCardinal 𝕀 μ) (hLessOrEqual : ℳ.CardinalLessOrEqual 𝕀 κ μ) :
    κ = μ ∨ ℳ.mem κ μ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hκ.1 hμ.1 with hSame | hκμ | hμκ
  · exact Or.inl hSame
  · exact Or.inr hκμ
  · rcases hLessOrEqual with ⟨forward, hForward⟩
    letₛ reverse := ⟪μ ↪ κ⟫ using 𝕀 via (hκ.1.transitive μ hμκ)
    have hEq := ZF.equinumerous_of_injections hZF 𝕀 hForward hreverse
    exact False.elim <| hκ.2 μ hμκ <| hEq.symm hZF 𝕀
end Structure.IsCardinal
namespace Structure.IsCofinalOrdinalSequence
/-- 共尾序列给出从其长度到目标序数的模型内部函数。 -/
theoremₛ isSetFunctionFromTo
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {sequence length α : ℳ.Domain} (hCofinal :
      ℳ.IsCofinalOrdinalSequence 𝕀 sequence length α) :
    ℳ.IsSetFunctionFromTo 𝕀 sequence length α := by
  have hSeq := hCofinal.isIncreasing.1.1
  refine ⟨hSeq.2.1, hSeq.2.2, fun index hIndex => ?_⟩
  obtain_dep ⟨value, hValue⟩ := (hSeq.2.2 index).mp hIndex
  exact ⟨value, hCofinal.value_mem hIndex hValue, hValue⟩
/-- 严格递增共尾序列的函数图在其定义域上单射。 -/
theoremₛ isSetInjectionFromTo
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {sequence length α : ℳ.Domain} (hCofinal) :
    ℳ.IsSetInjectionFromTo 𝕀 sequence length α := by
  have hFun := hCofinal.isSetFunctionFromTo
  refine ⟨hFun, fun first second output hFirst hSecond => ?_⟩
  have hFirstLen := hFun.input_mem_of_pairMember hFirst
  have hSecondLen := hFun.input_mem_of_pairMember hSecond
  have hConflict : ∀ {u v}, ℳ.mem u length → ℳ.mem v length → ℳ.mem u v →
      ℳ.PairMember 𝕀 u output sequence → ℳ.PairMember 𝕀 v output sequence → False :=
    fun {u v} hu hv huv huP hvP =>
      (hCofinal.isIncreasing.1.2 u hu output huP).wellOrder.linear.irrefl output
        (hCofinal.isIncreasing.2 u hu v hv huv output output huP hvP)
        (hCofinal.isIncreasing.2 u hu v hv huv output output huP hvP)
  rcases hCofinal.isIncreasing.1.1.1.compare_eq_l hZF.1 hFirstLen hSecondLen with
    hSame | hFirstSecond | hSecondFirst
  · exact hSame
  · exact False.elim <| hConflict hFirstLen hSecondLen hFirstSecond hFirst hSecond
  · exact False.elim <| hConflict hSecondLen hFirstLen hSecondFirst hSecond hFirst
/-- 构造共尾序列复合的公共极限与值域上界。 -/
private theorem cofinal_composition_core_l
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {outer inner outerLength innerLength α composition : ℳ.Domain}
    (hα : ℳ.IsLimitOrdinal α)
    (hOuterFun : ℳ.IsSetFunctionFromTo 𝕀 outer outerLength α)
    (hOuterLim : ℳ.IsOrdinalSequenceLimit 𝕀 α outer outerLength)
    (hOuterMono : ∀ i₁, ℳ.mem i₁ outerLength → ∀ i₂, ℳ.mem i₂ outerLength → ℳ.mem i₁ i₂ →
      ∀ v₁ v₂, ℳ.PairMember 𝕀 i₁ v₁ outer → ℳ.PairMember 𝕀 i₂ v₂ outer → v₁ = v₂ ∨ ℳ.mem v₁ v₂)
    (hInner : ℳ.IsCofinalOrdinalSequence 𝕀 inner innerLength outerLength)
    (hCompFun : ℳ.IsSetFunctionFromTo 𝕀 composition innerLength α)
    (hCompPairs : ∀ x z, ℳ.PairMember 𝕀 x z composition ↔
      ℳ.mem x innerLength ∧ ∃ y, ℳ.PairMember 𝕀 x y inner ∧ ℳ.PairMember 𝕀 y z outer) :
    ℳ.IsOrdinalValuedSequence 𝕀 composition innerLength ∧
      ℳ.IsOrdinalSequenceLimit 𝕀 α composition innerLength ∧
      ∀ index, ℳ.mem index innerLength → ∀ value, ℳ.PairMember 𝕀 index value composition → ℳ.mem value α := by
  have hInnerFun := hInner.isSetFunctionFromTo
  have hCompOrd : ℳ.IsOrdinalValuedSequence 𝕀 composition innerLength :=
    ⟨⟨hInner.isIncreasing.1.1.1, hCompFun.1, hCompFun.2.1⟩,
      fun _ _ _ hv => hα.1.mem <| hCompFun.output_mem_of_pairMember hv⟩
  letₛ compRange := ⟪ranₛ(composition)⟫
  obtain_dep ⟨outerRange, hOuterRange, hOuterUnion⟩ := hOuterLim.2.2
  obtain_dep ⟨innerRange, hInnerRange, hInnerUnion⟩ := hInner.isLimit.2.2
  have hCompUnion : ℳ.IsUnionOf α compRange := by
    intro value
    constructor
    · intro hv
      obtain_dep ⟨ov, hovR, hvo⟩ := (hOuterUnion value).mp hv
      obtain_dep ⟨oi, hoiV⟩ := (hOuterRange ov).mp hovR
      have hoiL := hOuterFun.input_mem_of_pairMember hoiV
      obtain_dep ⟨iv, hivR, hoii⟩ := (hInnerUnion oi).mp hoiL
      obtain_dep ⟨ii, hiiV⟩ := (hInnerRange iv).mp hivR
      have hiiL := hInnerFun.input_mem_of_pairMember hiiV
      have hivL := hInner.value_mem hiiL hiiV
      obtain_dep ⟨cv, hcvα, hic⟩ := hOuterFun.2.2 iv hivL
      have hCompV : ℳ.PairMember 𝕀 ii cv composition :=
        (hCompPairs ii cv).mpr ⟨hiiL, iv, hiiV, hic⟩
      have hMem : ℳ.mem value cv := by
        rcases hOuterMono oi hoiL iv hivL hoii ov cv hoiV hic with rfl | hovcv
        · exact hvo
        · exact (hα.1.mem hcvα).transitive ov hovcv value hvo
      exact ⟨cv, (hcompRange cv).mpr ⟨ii, hCompV⟩, hMem⟩
    · rintro ⟨cv, hcvR, hvc⟩
      obtain_dep ⟨i, hiv⟩ := (hcompRange cv).mp hcvR
      balance [hα.1.transitive, hCompFun.output_mem_of_pairMember]
  refine ⟨hCompOrd, ⟨hα.1, hCompOrd, compRange, hcompRange, hCompUnion⟩, ?_⟩
  intro _ _ _ hv
  balance [hCompFun.output_mem_of_pairMember]
/--
若 `inner` 在 `length` 中共尾，而 `outer` 在 `α` 中共尾，则函数复合
`outer ∘ inner` 仍在 `α` 中共尾。
-/
theoremₛ isCofinal_composition_l
    .. (hZF)
    {𝒞} (𝕀)
    {outer inner outerLength innerLength α composition} (hOuter :
      ℳ.IsCofinalOrdinalSequence 𝕀
        outer outerLength α) (hInner :
      ℳ.IsCofinalOrdinalSequence 𝕀
        inner innerLength outerLength)
    (hCompositionFunction : ℳ.IsSetFunctionFromTo 𝕀 composition innerLength α)
    (hCompositionPairs : ∀ x z, ℳ.PairMember 𝕀 x z composition ↔
      ℳ.mem x innerLength ∧ ∃ y, ℳ.PairMember 𝕀 x y inner ∧ ℳ.PairMember 𝕀 y z outer) :
    ℳ.IsCofinalOrdinalSequence 𝕀 composition innerLength α := by
  obtain_dep ⟨hCompOrd, hCompLim, hVal⟩ := cofinal_composition_core_l hZF 𝕀 hOuter.isLimitOrdinal
    hOuter.isSetFunctionFromTo hOuter.isLimit
    (fun i₁ h₁ i₂ h₂ h₁₂ v₁ v₂ hv₁ hv₂ => Or.inr <| hOuter.isIncreasing.2 i₁ h₁ i₂ h₂ h₁₂ v₁ v₂ hv₁ hv₂)
    hInner hCompositionFunction hCompositionPairs
  refine ⟨hOuter.isLimitOrdinal, ⟨hCompOrd, fun left _ right _ _ leftValue rightValue hLeftVal hRightVal => ?_⟩,
    hCompLim, hVal⟩
  obtain_dep ⟨_, _, _, _⟩ := (hCompositionPairs left leftValue).mp hLeftVal
  obtain_dep ⟨_, _, _, _⟩ := (hCompositionPairs right rightValue).mp hRightVal
  balance [hOuter.isIncreasing.2, hInner.isIncreasing.2, hInner.value_mem]
/-- 构造严格递增共尾列的内部复合。 -/
theoremₛ exists_composition
    .. (hZF) (𝕀)
    (hOuter hInner) :
    ∃ composition, ℳ.IsCofinalOrdinalSequence 𝕀 composition innerLength α := by
  letₛ composition := ⟪outer ∘ inner⟫ via hInner.isSetFunctionFromTo, hOuter.isSetFunctionFromTo
    with hCompositionFunction, hCompositionPairs
  exact ⟨composition, by balance [hOuter.isCofinal_composition_l]⟩
end Structure.IsCofinalOrdinalSequence
namespace Structure.IsCofinalNondecreasingOrdinalSequence
/--
若 `inner` 在 `outerLength` 中严格共尾，而 `outer` 在 `α` 中非递减共尾，
则函数复合 `outer ∘ inner` 仍在 `α` 中非递减共尾。
-/
theoremₛ exists_composition
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {outer inner outerLength innerLength α : ℳ.Domain} (hOuter :
      ℳ.IsCofinalNondecreasingOrdinalSequence 𝕀
        outer outerLength α) (hInner :
      ℳ.IsCofinalOrdinalSequence 𝕀
        inner innerLength outerLength) :
    ∃ composition,
      ℳ.IsCofinalNondecreasingOrdinalSequence 𝕀
        composition innerLength α := by
  letₛ composition := ⟪outer ∘ inner⟫ via hInner.isSetFunctionFromTo, hOuter.isSetFunctionFromTo
    with hCompositionFunction, hCompositionPairs
  obtain_dep ⟨hCompOrd, hCompLim, hVal⟩ :=
    Structure.IsCofinalOrdinalSequence.cofinal_composition_core_l hZF 𝕀 hOuter.isLimitOrdinal
      hOuter.isSetFunctionFromTo hOuter.isLimit hOuter.isNondecreasing.2
      hInner hCompositionFunction hCompositionPairs
  refine ⟨composition, hOuter.isLimitOrdinal,
    ⟨hCompOrd, fun left _ right _ _ leftValue rightValue hLeftVal hRightVal => ?_⟩, hCompLim, hVal⟩
  obtain_dep ⟨_, _, _, _⟩ := (hCompositionPairs left leftValue).mp hLeftVal
  obtain_dep ⟨_, _, _, _⟩ := (hCompositionPairs right rightValue).mp hRightVal
  balance [hOuter.isNondecreasing.2, hInner.isIncreasing.2, hInner.value_mem]
end Structure.IsCofinalNondecreasingOrdinalSequence
namespace Structure.IsCofinality
/-- 引理 3.6：若 `κ = cf(α)` 且 `μ = cf(κ)`，则 `μ = κ`。 -/
theoremₛ idempotent
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {α κ μ : ℳ.Domain} (hκ : ℳ.IsCofinality 𝕀 κ α) (hμ : ℳ.IsCofinality 𝕀 μ κ) :
    μ = κ := by
  obtain_dep ⟨outer, hOuter⟩ := hκ.hasCofinalSequence
  obtain_dep ⟨inner, hInner⟩ := hμ.hasCofinalSequence
  obtain_dep ⟨composition, hComposition⟩ := hOuter.exists_composition hZF 𝕀 hInner
  exact hμ.isCardinal.1.eq_of_eq_or_mem
    (hμ.isCardinal.eq_or_mem_of_cardinalLessOrEqual
      hZF 𝕀 hκ.isCardinal ⟨inner, hInner.isSetInjectionFromTo hZF 𝕀⟩)
    (hκ.minimal ⟨composition, hComposition⟩)
end Structure.IsCofinality
end SetTheory
end YesMetaZFC
