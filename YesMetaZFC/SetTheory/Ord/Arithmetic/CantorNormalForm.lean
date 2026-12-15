import YesMetaZFC.SetTheory.Ord.Arithmetic.CantorNormalForm.Basic
import YesMetaZFC.Tactic.Witness.Let
/-!
# Cantor 正规形的存在性与唯一性
先确定首指数及有限系数，再按余项递归构造有限展开；同一接口证明展开唯一。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace ZF
/-- 唯一存在性前提下的两见证相等。 -/
private theorem unique_val_eq {ℳ : Structure.{u}} {P : ℳ.Domain → Prop}
    (hEx : ∃ value, P value ∧ ∀ other, P other → other = value)
    {first second : ℳ.Domain} (hFirst : P first) (hSecond : P second) :
    first = second := by
  obtain_dep ⟨_, _, hUnique⟩ := hEx
  exact (hUnique first hFirst).trans (hUnique second hSecond).symm
/-- 序数不可能同时互属（避免 `α ∈ β ∈ α` 矛盾）。 -/
private theorem ordinal_not_mem_cycle {ℳ : Structure.{u}} {α β : ℳ.Domain}
    (hα : ℳ.IsOrdinal α) (hαβ : ℳ.mem α β) (hβα : ℳ.mem β α) : False :=
  have hSelf := hα.transitive β hβα α hαβ
  hα.wellOrder.linear.irrefl α hSelf hSelf
/-- 若序数 `x` 严格小于序数 `y`，则 `x` 的后继不大于 `y`。 -/
private theorem successor_eq_or_mem_of_mem {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP)
    {x s y : ℳ.Domain} (hx : ℳ.IsOrdinal x) (hs : ℳ.SuccessorOf s x)
    (hy : ℳ.IsOrdinal y) (hxy : ℳ.mem x y) :
    s = y ∨ ℳ.mem s y := by
  have hsOrd := KP.successor_isOrdinal hKP hx hs
  rcases KP.ordinal_trichotomy_l hKP hsOrd hy with hEq | hsy | hys
  · exact Or.inl hEq
  · exact Or.inr hsy
  · rcases (hs y).mp hys with hyx | hSame
    · exact False.elim <| ordinal_not_mem_cycle hx hxy hyx
    · have hEq := hKP.1.eq_of_same_members y x hSame
      subst y
      exact False.elim <| hx.wellOrder.linear.irrefl x hxy hxy
/-- 以 `ω` 为底、序数为指数的序数幂必非空。 -/
private theorem omega_exp_nonempty {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {ω exponent power : ℳ.Domain} (hω : ℳ.IsOmega ω) (hExponent : ℳ.IsOrdinal exponent)
    (hPower : ℳ.IsOrdinalExponentiation 𝕀 power ω exponent) :
    ∃ member, ℳ.mem member power := by
  obtain_dep ⟨one, _, hOneOmega⟩ := hω.exists_ordinalOne_mem
  exact ordinalExponentiation_isNonemptyOnOrdinals hZF 𝕀
    (hω.isOrdinal (ZF.modelsKP hZF)) ⟨one, hOneOmega⟩ exponent hExponent power hPower
/-- 值域受限的序列本身即为对应长度的函数序列。 -/
private theorem isSequenceIn_isSequenceOfLength {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} {𝕀 : 𝒞.Interpretation ℳ}
    {sequence length target : ℳ.Domain}
    (hSeq : ℳ.IsSequenceIn 𝕀 sequence length target) :
    ℳ.IsSequenceOfLength 𝕀 sequence length :=
  ⟨hSeq.1, hSeq.2.1, hSeq.2.2.1⟩
/-- 定义域为空的任意两个序列图完全相等。 -/
private theorem eq_of_empty_domain_sequence {ℳ : Structure.{u}} (hExt : Extensional ℳ)
    {𝒞 : Definitional.Project.OrderedPairConvention} {𝕀 : 𝒞.Interpretation ℳ}
    {first second length : ℳ.Domain}
    (hEmpty : ∀ input, ¬ ℳ.mem input length)
    (hFirst : ℳ.IsSequenceOfLength 𝕀 first length)
    (hSecond : ℳ.IsSequenceOfLength 𝕀 second length) :
    first = second := by
  apply hFirst.2.1.1.eq_of_pairMember_iff hExt hSecond.2.1.1
  intro input output
  constructor <;> intro hVal
  · exact False.elim <| hEmpty input ((hFirst.2.2 input).mpr ⟨output, hVal⟩)
  · exact False.elim <| hEmpty input ((hSecond.2.2 input).mpr ⟨output, hVal⟩)
/-- 零序数具有空项列的内部 Cantor 正规形。 -/
theoremₛ exists_cantorNormalForm_of_empty
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {ω zero : ℳ.Domain} (hω : ℳ.IsOmega ω) (hZero : ∀ value, ¬ ℳ.mem value zero) :
    ∃ length exponents coefficients values,
      ℳ.IsCantorNormalForm 𝕀
        ω zero length exponents coefficients values := by
  have hZeroOrdinal := Structure.IsOrdinal.of_no_members hZero
  have hZeroOmega : ℳ.mem zero ω := hω.empty_mem_l hZF.1 hZero
  have hZeroSequence := Structure.IsSequenceOfLength.empty 𝕀 hZero
  have hIncreasing : ℳ.IsIncreasingOrdinalSequence 𝕀 zero zero :=
    ⟨⟨hZeroSequence, fun index hIndex => False.elim (hZero index hIndex)⟩,
      fun left hLeft => False.elim (hZero left hLeft)⟩
  have hCoefficients : ℳ.IsSequenceIn 𝕀 zero zero ω :=
    ⟨hZeroOrdinal, hZeroSequence.2.1, hZeroSequence.2.2,
      fun input hInput => False.elim (hZero input hInput)⟩
  obtain_dep ⟨one, hOneSuccessor, hOneOmega⟩ := hω.1.2 zero hZeroOmega
  have hOneOrdinal := KP.successor_isOrdinal (ZF.modelsKP hZF) hZeroOrdinal hOneSuccessor
  obtain_dep ⟨values, hValuesLength, hValuesPairs⟩ :=
    Structure.IsSequenceOfLength.exists_append (ZF.modelsKP hZF) 𝕀 hZeroSequence hOneOrdinal hOneSuccessor
  have hValuesOrdinal : ℳ.IsOrdinalValuedSequence 𝕀 values one := by
    refine ⟨hValuesLength, fun index hIndex value hValue => ?_⟩
    rcases (hValuesPairs index value).mp hValue with hOld | ⟨_, hValueZero⟩
    · exact False.elim (hZero index ((hZeroSequence.2.2 index).mpr ⟨value, hOld⟩))
    · subst value; exact hZeroOrdinal
  have hZeroValue : ℳ.PairMember 𝕀 zero zero values := (hValuesPairs zero zero).mpr (Or.inr ⟨rfl, rfl⟩)
  exact_pack ⟨zero, zero, zero, values,
    hZeroOmega, hIncreasing, hCoefficients,
    one, hOneSuccessor, hValuesOrdinal,
    ⟨zero, hZero, hZeroValue⟩, hZeroValue,
    fun index hIndex => False.elim (hZero index hIndex)⟩
/--
每个非零序数恰好落在相邻两个 `ω` 幂之间。
这里先构造一个首指数；其唯一性将在正规形唯一性证明中由幂值严格单调性直接推出。
-/
theoremₛ ordinalExponentiation_exists_leadingExponent
    .. (hZF)
    {𝒞} (𝕀)
    {ω α} (hω) (hα : ℳ.IsOrdinal α) (hαNonempty : ∃ value, ℳ.mem value α) :
    ∃ exponent successor power successorPower,
      ℳ.IsOrdinal exponent ∧
        ℳ.SuccessorOf successor exponent ∧
        ℳ.IsOrdinalExponentiation 𝕀
          power ω exponent ∧
        ℳ.IsOrdinalExponentiation 𝕀
          successorPower ω successor ∧ (power = α ∨ ℳ.mem power α) ∧
        ℳ.mem α successorPower := by
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  obtain_dep ⟨one, hOne, hOneOmega⟩ := hω.exists_ordinalOne_mem
  letₛ ordinalSuccessor := ⟪succₛ(α)⟫ with hαSuccessor
  have hαSuccessorOrdinal := KP.successor_isOrdinal (ZF.modelsKP hZF) hα hαSuccessor
  letₛ candidateBound := ⟪succₛ(ordinalSuccessor)⟫ with hCandidateBound
  have hCandidateBoundOrdinal := KP.successor_isOrdinal (ZF.modelsKP hZF) hαSuccessorOrdinal hCandidateBound
  obtain_dep ⟨upperPower, hUpperPower, _⟩ :=
    ordinalExponentiation_existsUnique hZF 𝕀 hωOrdinal hαSuccessorOrdinal
  have hαSuccessorPower :=
    ordinalExponentiation_exponent_eq_or_mem hZF 𝕀 hωOrdinal hOne hOneOmega hαSuccessorOrdinal hUpperPower
  have hαOrdinalSuccessor := hαSuccessor.predecessor_mem
  have hαUpperPower : ℳ.mem α upperPower := by
    rcases hαSuccessorPower with hEqual | hMember
    · simpa [hEqual] using hαOrdinalSuccessor
    · exact (ordinalExponentiation_isOrdinal hZF 𝕀 hωOrdinal hαSuccessorOrdinal hUpperPower).transitive
        ordinalSuccessor hMember α hαOrdinalSuccessor
  letₛ candidates := ⟪candidate ∈ candidateBound |
    ∃ power, ordExp(power, ω, candidate) ∧ α ∈ power⟫ using 𝕀 with hCandidatesSemantic
  have hCandidatesSubset : ℳ.MemberSubset candidates candidateBound :=
    fun candidate hCandidate => ((hCandidatesSemantic candidate).mp hCandidate).1
  have hCandidatesNonempty : ∃ candidate, ℳ.mem candidate candidates :=
    ⟨ordinalSuccessor, (hCandidatesSemantic ordinalSuccessor).mpr
      ⟨hCandidateBound.predecessor_mem, upperPower, hUpperPower, hαUpperPower⟩⟩
  obtain_dep ⟨least, hLeastCandidate, hLeast⟩ :=
    hCandidateBoundOrdinal.least_eq_l hZF.1 hCandidatesSubset hCandidatesNonempty
  have hLeastData := (hCandidatesSemantic least).mp hLeastCandidate
  obtain_dep ⟨leastPower, hLeastPower, hαLeastPower⟩ := hLeastData.2
  have hLeastOrdinal := hCandidateBoundOrdinal.mem hLeastData.1
  rcases hLeastOrdinal.classify hZF.1 with hLeastEmpty | hLeastSuccessor | hLeastLimit
  · obtain_dep ⟨zero, hZero, hLeastPowerSuccessor⟩ :=
      (ordinalExponentiation_zero_iff hZF 𝕀 hωOrdinal hLeastEmpty).mp hLeastPower
    rcases (hLeastPowerSuccessor α).mp hαLeastPower with hαZero | hαSame
    · exact False.elim (hZero α hαZero)
    · have hαEq := hZF.1.eq_of_same_members α zero hαSame
      subst α
      obtain_dep ⟨value, hValue⟩ := hαNonempty
      exact False.elim (hZero value hValue)
  · obtain_dep ⟨exponent, hExponentOrdinal, hLeastSuccessor⟩ := hLeastSuccessor
    have hExponentLeast := hLeastSuccessor.predecessor_mem
    obtain_dep ⟨power, hPower, _⟩ := ordinalExponentiation_existsUnique hZF 𝕀 hωOrdinal hExponentOrdinal
    have hNotOrdinalPower : ¬ ℳ.mem α power := by
      intro hαPower
      have hExponentBound := hCandidateBoundOrdinal.transitive least hLeastData.1 exponent hExponentLeast
      have hExponentCandidate := (hCandidatesSemantic exponent).mpr ⟨hExponentBound, power, hPower, hαPower⟩
      rcases hLeast exponent hExponentCandidate with hLeastEq | hLeastExponent
      · subst least
        balance [hExponentOrdinal.wellOrder.linear.irrefl]
      · balance [hLeastOrdinal.wellOrder.linear.irrefl, hLeastOrdinal.transitive]
    have hPowerOrdinal := ordinalExponentiation_isOrdinal hZF 𝕀 hωOrdinal hExponentOrdinal hPower
    have hPowerLeOrdinal : power = α ∨ ℳ.mem power α := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hPowerOrdinal hα with
        hPowerEq | hPowerOrdinalOrder | hαPower
      · exact Or.inl hPowerEq
      · exact Or.inr hPowerOrdinalOrder
      · exact False.elim (hNotOrdinalPower hαPower)
    exact_pack ⟨exponent, least, power, leastPower,
      hExponentOrdinal, hLeastSuccessor, hPower, hLeastPower, hPowerLeOrdinal, hαLeastPower⟩
  · obtain_dep ⟨range, hRange, hUnion⟩ :=
      (ordinalExponentiation_limit_iff hZF 𝕀 hωOrdinal hLeastLimit).mp hLeastPower
    obtain_dep ⟨earlierPower, hEarlierPowerRange, hαEarlierPower⟩ := (hUnion α).mp hαLeastPower
    obtain_dep ⟨earlier, hEarlierLeast, hEarlierPower⟩ := (hRange earlierPower).mp hEarlierPowerRange
    have hEarlierBound := hCandidateBoundOrdinal.transitive least hLeastData.1 earlier hEarlierLeast
    have hEarlierCandidate := (hCandidatesSemantic earlier).mpr ⟨hEarlierBound, earlierPower, hEarlierPower, hαEarlierPower⟩
    rcases hLeast earlier hEarlierCandidate with hLeastEq | hLeastEarlier
    · subst least
      exact False.elim <| (hLeastLimit.1.mem hEarlierLeast).wellOrder.linear.irrefl earlier hEarlierLeast hEarlierLeast
    · exact False.elim <| ordinal_not_mem_cycle hLeastOrdinal hLeastEarlier hEarlierLeast
/-- 同一非零序数的相邻 `ω` 幂区间具有唯一指数。 -/
theoremₛ ordinalExponentiation_leadingExponent_unique
    .. (hZF)
    {𝒞} (𝕀)
    {ω α firstExponent firstSuccessor firstPower firstSuccessorPower secondExponent secondSuccessor secondPower secondSuccessorPower} (hω) (hFirstExponent : ℳ.IsOrdinal firstExponent) (hFirstSuccessor :
      ℳ.SuccessorOf firstSuccessor firstExponent) (hFirstPower :
      ℳ.IsOrdinalExponentiation 𝕀
        firstPower ω firstExponent) (hFirstSuccessorPower :
      ℳ.IsOrdinalExponentiation 𝕀
        firstSuccessorPower ω firstSuccessor) (hFirstPowerLe :
      firstPower = α ∨ ℳ.mem firstPower α) (hαFirstSuccessorPower :
      ℳ.mem α firstSuccessorPower) (hSecondExponent : ℳ.IsOrdinal secondExponent) (hSecondSuccessor :
      ℳ.SuccessorOf secondSuccessor secondExponent) (hSecondPower :
      ℳ.IsOrdinalExponentiation 𝕀
        secondPower ω secondExponent) (hSecondSuccessorPower :
      ℳ.IsOrdinalExponentiation 𝕀
        secondSuccessorPower ω secondSuccessor) (hSecondPowerLe :
      secondPower = α ∨ ℳ.mem secondPower α) (hαSecondSuccessorPower :
      ℳ.mem α secondSuccessorPower) :
    firstExponent = secondExponent := by
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  obtain_dep ⟨one, hOne, hOneOmega⟩ := hω.exists_ordinalOne_mem
  have contradiction_of_lt {e1 s1 sp1 e2 p2 : ℳ.Domain}
      (he1 : ℳ.IsOrdinal e1) (hs1 : ℳ.SuccessorOf s1 e1)
      (hsp1 : ℳ.IsOrdinalExponentiation 𝕀 sp1 ω s1) (hαsp1 : ℳ.mem α sp1)
      (he2 : ℳ.IsOrdinal e2) (hp2 : ℳ.IsOrdinalExponentiation 𝕀 p2 ω e2)
      (hp2Le : p2 = α ∨ ℳ.mem p2 α) (he12 : ℳ.mem e1 e2) : False := by
    have hs1Ord := KP.successor_isOrdinal (ZF.modelsKP hZF) he1 hs1
    have hsp1Ord := ordinalExponentiation_isOrdinal hZF 𝕀 hωOrdinal hs1Ord hsp1
    have hαOrd := hsp1Ord.mem hαsp1
    have hs1Le := successor_eq_or_mem_of_mem (ZF.modelsKP hZF) he1 hs1 he2 he12
    have hsp1LeP2 : sp1 = p2 ∨ ℳ.mem sp1 p2 := by
      rcases hs1Le with hEq | hMem
      · subst e2
        exact Or.inl <| unique_val_eq (ordinalExponentiation_existsUnique hZF 𝕀 hωOrdinal hs1Ord) hsp1 hp2
      · exact Or.inr <| ordinalExponentiation_isIncreasingOnOrdinals hZF 𝕀 hωOrdinal
          hOne hOneOmega s1 e2 hs1Ord he2 hMem sp1 p2 hsp1 hp2
    rcases eqOrMem_trans hαOrd hsp1LeP2 hp2Le with hEq | hMem
    · subst α; exact hsp1Ord.wellOrder.linear.irrefl sp1 hαsp1 hαsp1
    · exact ordinal_not_mem_cycle hsp1Ord hMem hαsp1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hFirstExponent hSecondExponent with
    hEq | hFirstSecond | hSecondFirst
  · exact hEq
  · exact False.elim <| contradiction_of_lt hFirstExponent hFirstSuccessor hFirstSuccessorPower
      hαFirstSuccessorPower hSecondExponent hSecondPower hSecondPowerLe hFirstSecond
  · exact False.elim <| contradiction_of_lt hSecondExponent hSecondSuccessor hSecondSuccessorPower
      hαSecondSuccessorPower hFirstExponent hFirstPower hFirstPowerLe hSecondFirst
/--
首指数幂作除数时，商是非零自然数。
上界 `α < ω^(exponent+1)` 排除商达到 `ω`，下界
`ω^exponent ≤ α` 排除零商。
-/
theoremₛ ordinalDivision_omegaPower_quotient_mem_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω α exponent successor power successorPower quotient remainder} (hω) (hExponent : ℳ.IsOrdinal exponent) (hSuccessor : ℳ.SuccessorOf successor exponent) (hPower :
      ℳ.IsOrdinalExponentiation 𝕀 power ω exponent) (hSuccessorPower :
      ℳ.IsOrdinalExponentiation 𝕀
        successorPower ω successor) (hPowerLeOrdinal : power = α ∨ ℳ.mem power α) (hαSuccessorPower : ℳ.mem α successorPower) (hDivision :
      ℳ.IsOrdinalDivision 𝕀
        α power quotient remainder) :
    ℳ.mem quotient ω ∧
      ∃ member, ℳ.mem member quotient := by
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  have hPowerOrdinal := ordinalExponentiation_isOrdinal hZF 𝕀 hωOrdinal hExponent hPower
  have hPowerNonempty := omega_exp_nonempty hZF 𝕀 hω hExponent hPower
  obtain_dep ⟨hQuotientOrdinal, hRemainderPower, product, hProduct, hDecomposition⟩ := hDivision
  have hRemainderOrdinal := hPowerOrdinal.mem hRemainderPower
  have hProductOrdinal := ordinalMultiplication_isOrdinal hZF 𝕀 hPowerOrdinal hQuotientOrdinal hProduct
  have hα := ordinalAddition_isOrdinal hZF 𝕀 hProductOrdinal hRemainderOrdinal hDecomposition
  have hProductLeOrdinal := ordinalAddition_left_eq_or_mem hZF 𝕀 hRemainderOrdinal hDecomposition
  have hαNotMemProduct : ¬ ℳ.mem α product := by
    intro hαProduct
    rcases hProductLeOrdinal with hProductEq | hProductOrdinalOrder
    · subst product; balance [hα.wellOrder.linear.irrefl]
    · balance [hα.wellOrder.linear.irrefl, hα.transitive]
  obtain_dep ⟨previousPower, hPreviousPower, hSuccessorProduct⟩ :=
    (ordinalExponentiation_successor_iff hZF 𝕀 hωOrdinal hExponent hSuccessor).mp hSuccessorPower
  have hPreviousPowerEq := unique_val_eq
    (ordinalExponentiation_existsUnique hZF 𝕀 hωOrdinal hExponent) hPreviousPower hPower
  subst previousPower
  have hQuotientOmega : ℳ.mem quotient ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP hZF) hQuotientOrdinal hωOrdinal with
      hQuotientEq | hQuotientOmega | hωQuotient
    · subst quotient
      have hProductEq := unique_val_eq
        (ordinalMultiplication_existsUnique hZF 𝕀 power hωOrdinal) hProduct hSuccessorProduct
      exact False.elim <| hαNotMemProduct <| by simpa [hProductEq] using hαSuccessorPower
    · exact hQuotientOmega
    · have hSuccessorPowerProduct := ordinalMultiplication_isIncreasingOnOrdinals
        hZF 𝕀 hPowerOrdinal hPowerNonempty ω quotient hωOrdinal hQuotientOrdinal hωQuotient
        successorPower product hSuccessorProduct hProduct
      exact False.elim <| hαNotMemProduct (hProductOrdinal.transitive successorPower hSuccessorPowerProduct α hαSuccessorPower)
  have hQuotientNonempty : ∃ member, ℳ.mem member quotient := by
    apply Classical.not_forall_not.mp
    intro hQuotientEmpty
    have hProductEmpty := (ordinalMultiplication_zero_iff hZF 𝕀 hPowerOrdinal hQuotientEmpty).mp hProduct
    have hαEqRemainder := ordinalAddition_empty_left hZF 𝕀 hProductEmpty remainder hRemainderOrdinal α hDecomposition
    subst α
    rcases hPowerLeOrdinal with hPowerEq | hPowerRemainder
    · subst power; balance [hRemainderOrdinal.wellOrder.linear.irrefl]
    · exact ordinal_not_mem_cycle hPowerOrdinal hPowerRemainder hRemainderPower
  exact ⟨hQuotientOmega, hQuotientNonempty⟩
/-- 表示非零序数的有界 Cantor 正规形具有非零长度。 -/
theoremₛ cantorNormalFormBelow_length_nonempty
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {ω bound α length exponents coefficients values : ℳ.Domain} (hαNonempty : ∃ member, ℳ.mem member α) (hForm :
      ℳ.IsCantorNormalFormBelow 𝕀
        ω bound α length exponents coefficients values) :
    ∃ index, ℳ.mem index length := by
  obtain_dep ⟨_, _, _, _, _, hValues, hInitial, hFinal, _⟩ := hForm
  apply Classical.not_forall_not.mp
  intro hNoLengthMember
  obtain_dep ⟨zero, hZero, hZeroValue⟩ := hInitial
  have hLengthEqZero : length = zero := by balance [hZF.1.eq_of_empty_l]
  subst length
  have hαEqZero := hValues.1.2.1.2 zero α zero hFinal hZeroValue
  subst α
  obtain_dep ⟨member, hMember⟩ := hαNonempty
  balance [hZero]
/-- 非零序数的普通 Cantor 正规形具有非零长度。 -/
theoremₛ cantorNormalForm_length_nonempty
    {ℳ : Structure.{u}} (hZF)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {ω α length exponents coefficients values : ℳ.Domain} (hαNonempty : ∃ member, ℳ.mem member α) (hForm :
      ℳ.IsCantorNormalForm 𝕀
        ω α length exponents coefficients values) :
    ∃ index, ℳ.mem index length := by balance [cantorNormalFormBelow_length_nonempty]
/--
从表示非零序数的有界 Cantor 正规形读出最高次项。
返回的 `previous` 是去掉最高次项后的余项，`coefficient` 是非零自然数，并且最高
指数给出相邻幂区间 `power ≤ α < successorPower`。
-/
theoremₛ cantorNormalFormBelow_exists_leadingTerm_of_length_nonempty
    .. (hZF)
    {𝒞} (𝕀)
    {ω bound α length exponents coefficients values} (hω) (hLengthNonempty : ∃ index, ℳ.mem index length) (hForm :
      ℳ.IsCantorNormalFormBelow 𝕀
        ω bound α length exponents coefficients values) :
    ∃ previousLength exponent coefficient previous
        power successor successorPower,
      ℳ.mem previousLength ω ∧
        ℳ.SuccessorOf length previousLength ∧
        ℳ.PairMember 𝕀
          previousLength exponent exponents ∧
        ℳ.PairMember 𝕀
          previousLength coefficient coefficients ∧
        ℳ.PairMember 𝕀
          previousLength previous values ∧
        ℳ.IsOrdinal exponent ∧
        ℳ.mem coefficient ω ∧ (∃ member, ℳ.mem member coefficient) ∧
        ℳ.IsOrdinalExponentiation 𝕀
          power ω exponent ∧
        ℳ.IsOrdinalDivision 𝕀
          α power coefficient previous ∧
        ℳ.SuccessorOf successor exponent ∧
        ℳ.IsOrdinalExponentiation 𝕀
          successorPower ω successor ∧ (power = α ∨ ℳ.mem power α) ∧
        ℳ.mem α successorPower := by
  obtain_dep ⟨hLengthOmega, hExponents, hCoefficients,
    valueLength, hValueLengthSuccessor, hValues, _, hFinal, hSteps⟩ := hForm
  obtain_dep ⟨previousLength, hPreviousLengthOmega, hLengthSuccessor⟩ :=
    hω.exists_predecessor_of_mem_of_nonempty hZF hLengthOmega hLengthNonempty
  have hPreviousLengthLength := hLengthSuccessor.predecessor_mem
  obtain_dep ⟨exponent, hExponentValue⟩ := (hExponents.1.1.2.2 previousLength).mp hPreviousLengthLength
  obtain_dep ⟨coefficient, hCoefficientOmega, hCoefficientValue⟩ :=
    hCoefficients.2.2.2 previousLength hPreviousLengthLength
  have hPreviousLengthValueLength :=
    hValues.1.1.transitive length hValueLengthSuccessor.predecessor_mem previousLength hPreviousLengthLength
  obtain_dep ⟨previous, hPreviousValue⟩ := (hValues.1.2.2 previousLength).mp hPreviousLengthValueLength
  obtain_dep ⟨hCoefficientNonempty, next, power, monomial, output,
    hNext, hPower, hPreviousPower, _, hMonomial, hOutput, hPowerLeOutput, hNextOutput⟩ :=
    hSteps previousLength hPreviousLengthLength exponent coefficient previous
      hExponentValue hCoefficientValue hPreviousValue
  have hNextEq : next = length := by balance [Structure.SuccessorOf.eq, hZF.1]
  subst next
  have hOutputEq := hValues.1.2.1.2 length output α hNextOutput hFinal
  subst output
  have hExponentOrdinal := hExponents.1.2 previousLength hPreviousLengthLength exponent hExponentValue
  have hCoefficientOrdinal := hω.members_areOrdinals (ZF.modelsKP hZF) coefficient hCoefficientOmega
  have hDivision : ℳ.IsOrdinalDivision 𝕀 α power coefficient previous :=
    ⟨hCoefficientOrdinal, hPreviousPower, monomial, hMonomial, hOutput⟩
  letₛ successor := ⟪succₛ(exponent)⟫ with hSuccessor
  have hSuccessorOrdinal := KP.successor_isOrdinal (ZF.modelsKP hZF) hExponentOrdinal hSuccessor
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  obtain_dep ⟨successorPower, hSuccessorPower, _⟩ :=
    ordinalExponentiation_existsUnique hZF 𝕀 hωOrdinal hSuccessorOrdinal
  obtain_dep ⟨previousPower, hPreviousPower', hSuccessorPowerProduct⟩ :=
    (ordinalExponentiation_successor_iff hZF 𝕀 hωOrdinal hExponentOrdinal hSuccessor).mp hSuccessorPower
  have hPreviousPowerEq := unique_val_eq
    (ordinalExponentiation_existsUnique hZF 𝕀 hωOrdinal hExponentOrdinal) hPreviousPower' hPower
  subst previousPower
  have hPowerOrdinal := ordinalExponentiation_isOrdinal hZF 𝕀 hωOrdinal hExponentOrdinal hPower
  have hαSuccessorPower : ℳ.mem α successorPower :=
    (ordinalMultiplication_mem_iff hZF 𝕀 hPowerOrdinal hωOrdinal hSuccessorPowerProduct).mpr
      ⟨coefficient, hCoefficientOmega, monomial, hMonomial, previous, hPreviousPower, hOutput⟩
  exact_pack ⟨previousLength, exponent, coefficient, previous, power, successor, successorPower,
    hPreviousLengthOmega, hLengthSuccessor, hExponentValue, hCoefficientValue, hPreviousValue,
    hExponentOrdinal, hCoefficientOmega, hCoefficientNonempty, hPower, hDivision,
    hSuccessor, hSuccessorPower, hPowerLeOutput, hαSuccessorPower⟩
/-- 从表示非零序数的有界 Cantor 正规形读出最高次项。 -/
theoremₛ cantorNormalFormBelow_exists_leadingTerm
    .. (hZF)
    {𝒞} (𝕀)
    {ω bound α length exponents coefficients values} (hω) (hαNonempty : ∃ member, ℳ.mem member α) (hForm :
      ℳ.IsCantorNormalFormBelow 𝕀
        ω bound α length exponents coefficients values) :
    ∃ previousLength exponent coefficient previous
        power successor successorPower,
      ℳ.mem previousLength ω ∧
        ℳ.SuccessorOf length previousLength ∧
        ℳ.PairMember 𝕀
          previousLength exponent exponents ∧
        ℳ.PairMember 𝕀
          previousLength coefficient coefficients ∧
        ℳ.PairMember 𝕀
          previousLength previous values ∧
        ℳ.IsOrdinal exponent ∧
        ℳ.mem coefficient ω ∧ (∃ member, ℳ.mem member coefficient) ∧
        ℳ.IsOrdinalExponentiation 𝕀
          power ω exponent ∧
        ℳ.IsOrdinalDivision 𝕀
          α power coefficient previous ∧
        ℳ.SuccessorOf successor exponent ∧
        ℳ.IsOrdinalExponentiation 𝕀
          successorPower ω successor ∧ (power = α ∨ ℳ.mem power α) ∧
        ℳ.mem α successorPower := by
  balance [cantorNormalFormBelow_exists_leadingTerm_of_length_nonempty,
    cantorNormalFormBelow_length_nonempty]
/-- 从非零序数的普通 Cantor 正规形读出最高次项。 -/
theoremₛ cantorNormalForm_exists_leadingTerm
    .. (hZF)
    {𝒞} (𝕀)
    {ω α length exponents coefficients values} (hω) (hαNonempty : ∃ member, ℳ.mem member α) (hForm :
      ℳ.IsCantorNormalForm 𝕀
        ω α length exponents coefficients values) :
    ∃ previousLength exponent coefficient previous
        power successor successorPower,
      ℳ.mem previousLength ω ∧
        ℳ.SuccessorOf length previousLength ∧
        ℳ.PairMember 𝕀
          previousLength exponent exponents ∧
        ℳ.PairMember 𝕀
          previousLength coefficient coefficients ∧
        ℳ.PairMember 𝕀
          previousLength previous values ∧
        ℳ.IsOrdinal exponent ∧
        ℳ.mem coefficient ω ∧ (∃ member, ℳ.mem member coefficient) ∧
        ℳ.IsOrdinalExponentiation 𝕀
          power ω exponent ∧
        ℳ.IsOrdinalDivision 𝕀
          α power coefficient previous ∧
        ℳ.SuccessorOf successor exponent ∧
        ℳ.IsOrdinalExponentiation 𝕀
          successorPower ω successor ∧ (power = α ∨ ℳ.mem power α) ∧
        ℳ.mem α successorPower := by balance [cantorNormalFormBelow_exists_leadingTerm]
/--
去掉有界 Cantor 正规形的最高次项后，函数图限制给出同一环境上界下的余项正规形。
-/
theoremₛ cantorNormalFormBelow_exists_prefix
    .. (hZF)
    {𝒞} (𝕀)
    {ω bound α length exponents coefficients values} (hω) (hαNonempty : ∃ member, ℳ.mem member α) (hForm :
      ℳ.IsCantorNormalFormBelow 𝕀
        ω bound α length exponents coefficients values) :
    ∃ previousLength exponent coefficient previous
        power successor successorPower
        previousExponents previousCoefficients previousValues,
      ℳ.mem previousLength ω ∧
        ℳ.SuccessorOf length previousLength ∧
        ℳ.PairMember 𝕀
          previousLength exponent exponents ∧
        ℳ.PairMember 𝕀
          previousLength coefficient coefficients ∧
        ℳ.PairMember 𝕀
          previousLength previous values ∧
        ℳ.IsOrdinal exponent ∧
        ℳ.mem coefficient ω ∧ (∃ member, ℳ.mem member coefficient) ∧
        ℳ.IsOrdinalExponentiation 𝕀
          power ω exponent ∧
        ℳ.IsOrdinalDivision 𝕀
          α power coefficient previous ∧
        ℳ.SuccessorOf successor exponent ∧
        ℳ.IsOrdinalExponentiation 𝕀
          successorPower ω successor ∧ (power = α ∨ ℳ.mem power α) ∧
        ℳ.mem α successorPower ∧
        ℳ.IsRestrictionOf 𝕀
          previousExponents exponents previousLength ∧
        ℳ.IsRestrictionOf 𝕀
          previousCoefficients coefficients previousLength ∧
        ℳ.IsRestrictionOf 𝕀
          previousValues values length ∧
        ℳ.IsCantorNormalFormBelow 𝕀
          ω bound previous previousLength
          previousExponents previousCoefficients previousValues := by
  obtain_dep ⟨previousLength, exponent, coefficient, previous, power, successor, successorPower,
    hPreviousLengthOmega, hLengthSuccessor, hExponentValue, hCoefficientValue, hPreviousValue,
    hExponentOrdinal, hCoefficientOmega, hCoefficientNonempty, hPower, hDivision,
    hSuccessor, hSuccessorPower, hPowerLeOrdinal, hαSuccessorPower⟩ :=
    cantorNormalFormBelow_exists_leadingTerm hZF 𝕀 hω hαNonempty hForm
  obtain_dep ⟨hLengthOmega, hExponents, hCoefficients,
    valueLength, hValueLengthSuccessor, hValues, hInitial, hFinal, hSteps⟩ := hForm
  have hLengthOrdinal := hExponents.1.1.1
  have hPreviousLengthLength := hLengthSuccessor.predecessor_mem
  have hPreviousLengthOrdinal := hLengthOrdinal.mem hPreviousLengthLength
  letₛ previousExponents := ⟪exponents ↾ previousLength⟫ using 𝕀 with hPreviousExponentsRestriction
  letₛ previousCoefficients := ⟪coefficients ↾ previousLength⟫ using 𝕀 with hPreviousCoefficientsRestriction
  letₛ previousValues := ⟪values ↾ length⟫ using 𝕀 with hPreviousValuesRestriction
  have hPreviousExponentsSequence :=
    hExponents.1.1.restriction hPreviousLengthLength hPreviousExponentsRestriction
  have hPreviousExponentsOrdinalValued : ℳ.IsOrdinalValuedSequence 𝕀 previousExponents previousLength := by
    refine ⟨hPreviousExponentsSequence, fun index hIndex value hValue => ?_⟩
    balance [hExponents.1.2, And.right, Iff.mp, hPreviousExponentsRestriction.2, hLengthOrdinal.transitive]
  have hPreviousExponents : ℳ.IsIncreasingOrdinalSequence 𝕀 previousExponents previousLength := by
    refine ⟨hPreviousExponentsOrdinalValued, fun left hLeft right hRight hLeftRight lv rv hlv hrv => ?_⟩
    have hLeftLength := hLengthOrdinal.transitive previousLength hPreviousLengthLength left hLeft
    have hRightLength := hLengthOrdinal.transitive previousLength hPreviousLengthLength right hRight
    exact hExponents.2 left hLeftLength right hRightLength hLeftRight lv rv
      ((hPreviousExponentsRestriction.2 left lv).mp hlv).2
      ((hPreviousExponentsRestriction.2 right rv).mp hrv).2
  have hPreviousCoefficientsSequence :=
    (isSequenceIn_isSequenceOfLength hCoefficients).restriction
      hPreviousLengthLength hPreviousCoefficientsRestriction
  have hPreviousCoefficients : ℳ.IsSequenceIn 𝕀 previousCoefficients previousLength ω := by
    refine ⟨hPreviousCoefficientsSequence.1, hPreviousCoefficientsSequence.2.1,
      hPreviousCoefficientsSequence.2.2, fun index hIndex => ?_⟩
    have hIndexLength := hLengthOrdinal.transitive previousLength hPreviousLengthLength index hIndex
    obtain_dep ⟨value, hValueOmega, hValue⟩ := hCoefficients.2.2.2 index hIndexLength
    exact ⟨value, hValueOmega, (hPreviousCoefficientsRestriction.2 index value).mpr ⟨hIndex, hValue⟩⟩
  have hPreviousValuesSequence :=
    hValues.1.restriction hValueLengthSuccessor.predecessor_mem hPreviousValuesRestriction
  have hPreviousValues : ℳ.IsOrdinalValuedSequence 𝕀 previousValues length := by
    refine ⟨hPreviousValuesSequence, fun index hIndex value hValue => ?_⟩
    exact hValues.2 index
      (hValues.1.1.transitive length hValueLengthSuccessor.predecessor_mem index hIndex)
      value ((hPreviousValuesRestriction.2 index value).mp hValue).2
  have hPreviousInitial :
      ∃ zero, (∀ member, ¬ ℳ.mem member zero) ∧ ℳ.PairMember 𝕀 zero zero previousValues := by
    obtain_dep ⟨zero, hZero, hZeroValue⟩ := hInitial
    have hZeroLength := hLengthOrdinal.empty_mem_of_nonempty (ZF.modelsKP hZF) ⟨previousLength, hPreviousLengthLength⟩ hZero
    exact ⟨zero, hZero, (hPreviousValuesRestriction.2 zero zero).mpr ⟨hZeroLength, hZeroValue⟩⟩
  have hPreviousFinal : ℳ.PairMember 𝕀 previousLength previous previousValues :=
    (hPreviousValuesRestriction.2 previousLength previous).mpr ⟨hPreviousLengthLength, hPreviousValue⟩
  have hPreviousSteps :
      ∀ index, ℳ.mem index previousLength →
        ℳ.IsCantorNormalFormStep 𝕀 ω bound previousExponents previousCoefficients previousValues index := by
    intro index hIndex oldExponent oldCoefficient oldPrevious hOldExponent hOldCoefficient hOldPrevious
    have hIndexLength := hLengthOrdinal.transitive previousLength hPreviousLengthLength index hIndex
    obtain_dep ⟨hOldCoefficientNonempty, next, oldPower, monomial, output,
      hNext, hOldPower, hOldPreviousPower, hOldPowerBound, hMonomial, hOutput,
      hOldPowerOutput, hNextOutput⟩ :=
      hSteps index hIndexLength oldExponent oldCoefficient oldPrevious
        ((hPreviousExponentsRestriction.2 index oldExponent).mp hOldExponent).2
        ((hPreviousCoefficientsRestriction.2 index oldCoefficient).mp hOldCoefficient).2
        ((hPreviousValuesRestriction.2 index oldPrevious).mp hOldPrevious).2
    have hIndexOrdinal := hPreviousLengthOrdinal.mem hIndex
    have hNextLePreviousLength :=
      successor_eq_or_mem_of_mem (ZF.modelsKP hZF) hIndexOrdinal hNext hPreviousLengthOrdinal hIndex
    have hNextLength : ℳ.mem next length := (hLengthSuccessor next).mpr <| by
      rcases hNextLePreviousLength with hEqual | hMember
      · subst next; exact Or.inr fun _ => Iff.rfl
      · exact Or.inl hMember
    exact_pack ⟨hOldCoefficientNonempty, next, oldPower, monomial, output,
      hNext, hOldPower, hOldPreviousPower, hOldPowerBound, hMonomial, hOutput,
      hOldPowerOutput, (hPreviousValuesRestriction.2 next output).mpr ⟨hNextLength, hNextOutput⟩⟩
  have hPreviousForm :
      ℳ.IsCantorNormalFormBelow 𝕀
        ω bound previous previousLength previousExponents previousCoefficients previousValues :=
    ⟨hPreviousLengthOmega, hPreviousExponents, hPreviousCoefficients,
      length, hLengthSuccessor, hPreviousValues, hPreviousInitial, hPreviousFinal, hPreviousSteps⟩
  exact_pack ⟨previousLength, exponent, coefficient, previous, power, successor, successorPower,
    previousExponents, previousCoefficients, previousValues,
    hPreviousLengthOmega, hLengthSuccessor, hExponentValue, hCoefficientValue, hPreviousValue,
    hExponentOrdinal, hCoefficientOmega, hCoefficientNonempty, hPower, hDivision,
    hSuccessor, hSuccessorPower, hPowerLeOrdinal, hαSuccessorPower,
    hPreviousExponentsRestriction, hPreviousCoefficientsRestriction, hPreviousValuesRestriction,
    hPreviousForm⟩
/-- 有界 Cantor 正规形若表示空序数，则其长度为空。 -/
theoremₛ cantorNormalFormBelow_length_empty_of_ordinal_empty
    .. (hZF)
    {𝒞} (𝕀)
    {ω bound α length exponents coefficients values} (hω) (hαEmpty : ∀ member, ¬ ℳ.mem member α) (hForm :
      ℳ.IsCantorNormalFormBelow 𝕀
        ω bound α length exponents coefficients values) :
    ∀ index, ¬ ℳ.mem index length := by
  intro index hIndex
  obtain_dep ⟨_, exponent, _, _, power, _, _, _, _, _, _, _, hExponent, _, _, hPower, _,
    _, _, hPowerLeOrdinal, _⟩ :=
    cantorNormalFormBelow_exists_leadingTerm_of_length_nonempty hZF 𝕀 hω ⟨index, hIndex⟩ hForm
  obtain_dep ⟨member, hMember⟩ := omega_exp_nonempty hZF 𝕀 hω hExponent hPower
  rcases hPowerLeOrdinal with hEqual | hMember'
  · exact hαEmpty member (by simpa [hEqual] using hMember)
  · balance [hαEmpty]
/-- 同一空序数的两个有界 Cantor 正规形完全相等。 -/
theoremₛ cantorNormalFormBelow_unique_of_ordinal_empty
    .. (hZF)
    {𝒞} (𝕀)
    {ω bound α firstLength firstExponents firstCoefficients firstValues secondLength secondExponents secondCoefficients secondValues} (hω hαEmpty) (hFirst :
      ℳ.IsCantorNormalFormBelow 𝕀
        ω bound α firstLength
        firstExponents firstCoefficients firstValues) (hSecond :
      ℳ.IsCantorNormalFormBelow 𝕀
        ω bound α secondLength
        secondExponents secondCoefficients secondValues) :
    firstLength = secondLength ∧
      firstExponents = secondExponents ∧
      firstCoefficients = secondCoefficients ∧
      firstValues = secondValues := by
  have hFirstLengthEmpty := cantorNormalFormBelow_length_empty_of_ordinal_empty hZF 𝕀 hω hαEmpty hFirst
  have hSecondLengthEmpty := cantorNormalFormBelow_length_empty_of_ordinal_empty hZF 𝕀 hω hαEmpty hSecond
  obtain_dep ⟨_, hFirstExponents, hFirstCoefficients,
    firstValueLength, hFirstValueLengthSuccessor, hFirstValues, _, hFirstFinal, _⟩ := hFirst
  obtain_dep ⟨_, hSecondExponents, hSecondCoefficients,
    secondValueLength, hSecondValueLengthSuccessor, hSecondValues, _, hSecondFinal, _⟩ := hSecond
  have hLengthEq : firstLength = secondLength := by balance [hZF.1.eq_of_empty_l]
  subst secondLength
  have hExponentsEq := eq_of_empty_domain_sequence hZF.1 hFirstLengthEmpty hFirstExponents.1.1 hSecondExponents.1.1
  have hCoefficientsEq := eq_of_empty_domain_sequence hZF.1 hFirstLengthEmpty
    (isSequenceIn_isSequenceOfLength hFirstCoefficients) (isSequenceIn_isSequenceOfLength hSecondCoefficients)
  have hValuesEq : firstValues = secondValues := by
    apply hFirstValues.1.2.1.1.eq_of_pairMember_iff hZF.1 hSecondValues.1.2.1.1
    intro input output
    have transfer {left right leftValueLength : ℳ.Domain}
        (hLeftValues : ℳ.IsOrdinalValuedSequence 𝕀 left leftValueLength)
        (hLeftValueLengthSuccessor : ℳ.SuccessorOf leftValueLength firstLength)
        (hLeftFinal : ℳ.PairMember 𝕀 firstLength α left)
        (hRightFinal : ℳ.PairMember 𝕀 firstLength α right)
        (hValue : ℳ.PairMember 𝕀 input output left) :
        ℳ.PairMember 𝕀 input output right := by
      have hInputValueLength := (hLeftValues.1.2.2 input).mpr ⟨output, hValue⟩
      rcases (hLeftValueLengthSuccessor input).mp hInputValueLength with hInputLength | hInputSame
      · exact False.elim (hFirstLengthEmpty input hInputLength)
      · have hInputEq := hZF.1.eq_of_same_members input firstLength hInputSame
        subst input
        have hOutputEq := hLeftValues.1.2.1.2 firstLength output α hValue hLeftFinal
        subst output
        exact hRightFinal
    constructor <;> balance [transfer]
  exact ⟨rfl, hExponentsEq, hCoefficientsEq, hValuesEq⟩
/-- 将新的最高次单项式追加到余项的对象层正规形。 -/
theoremₛ exists_cantorNormalForm_of_remainder
    .. (hZF)
    {𝒞} (𝕀)
    {ω α remainder length exponents coefficients values exponent successor power successorPower quotient} (hω) (hRemainderForm :
      ℳ.IsCantorNormalForm 𝕀
        ω remainder length exponents coefficients values) (hExponent hSuccessor hPower hSuccessorPower hPowerLeOrdinal) (hαSuccessorPower hDivision) :
    ∃ newLength newExponents newCoefficients newValues,
      ℳ.IsCantorNormalForm 𝕀
        ω α newLength
        newExponents newCoefficients newValues := by
  have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
  obtain_dep ⟨one, hOne, hOneOmega⟩ := hω.exists_ordinalOne_mem
  obtain_dep ⟨hQuotientOmega, hQuotientNonempty⟩ := ordinalDivision_omegaPower_quotient_mem_omega
    hZF 𝕀 hω hExponent hSuccessor hPower hSuccessorPower hPowerLeOrdinal hαSuccessorPower hDivision
  obtain_dep ⟨hQuotientOrdinal, hRemainderPower, product, hProduct, hDecomposition⟩ := hDivision
  have hPowerOrdinal := ordinalExponentiation_isOrdinal hZF 𝕀 hωOrdinal hExponent hPower
  have hRemainderOrdinal := hPowerOrdinal.mem hRemainderPower
  have hProductOrdinal := ordinalMultiplication_isOrdinal hZF 𝕀 hPowerOrdinal hQuotientOrdinal hProduct
  have hα := ordinalAddition_isOrdinal hZF 𝕀 hProductOrdinal hRemainderOrdinal hDecomposition
  obtain_dep ⟨hLengthOmega, hExponents, hCoefficients,
    valueLength, hValueLengthSuccessor, hValues, hInitial, hFinal, hSteps⟩ := hRemainderForm
  have hLengthOrdinal := hExponents.1.1.1
  obtain_dep ⟨newLength, hNewLengthSuccessor, hNewLengthOmega⟩ := hω.1.2 length hLengthOmega
  have hNewLengthOrdinal := hωOrdinal.mem hNewLengthOmega
  have hValueLengthEq : valueLength = newLength := by balance [Structure.SuccessorOf.eq, hZF.1]
  subst valueLength
  obtain_dep ⟨newValueLength, hNewValueLengthSuccessor, hNewValueLengthOmega⟩ := hω.1.2 newLength hNewLengthOmega
  have hNewValueLengthOrdinal := hωOrdinal.mem hNewValueLengthOmega
  obtain_dep ⟨newExponents, hNewExponentsLength, hNewExponentsPairs⟩ :=
    Structure.IsSequenceOfLength.exists_append (ZF.modelsKP hZF) 𝕀 hExponents.1.1 hNewLengthOrdinal hNewLengthSuccessor
  let coefficientSequence := isSequenceIn_isSequenceOfLength hCoefficients
  obtain_dep ⟨newCoefficients, hNewCoefficientsLength, hNewCoefficientsPairs⟩ :=
    Structure.IsSequenceOfLength.exists_append (ZF.modelsKP hZF) 𝕀
      coefficientSequence hNewLengthOrdinal hNewLengthSuccessor
  obtain_dep ⟨newValues, hNewValuesLength, hNewValuesPairs⟩ :=
    Structure.IsSequenceOfLength.exists_append (ZF.modelsKP hZF) 𝕀
      hValues.1 hNewValueLengthOrdinal hNewValueLengthSuccessor
  have hOldExponentMem :
      ∀ index, ℳ.mem index length → ∀ oldExponent, ℳ.PairMember 𝕀 index oldExponent exponents →
        ℳ.mem oldExponent exponent := by
    intro index hIndex oldExponent hOldExponent
    obtain_dep ⟨coefficient, _, hCoefficient⟩ := hCoefficients.2.2.2 index hIndex
    have hIndexNewLength := (hNewLengthSuccessor index).mpr (Or.inl hIndex)
    obtain_dep ⟨previous, hPrevious⟩ := (hValues.1.2.2 index).mp hIndexNewLength
    obtain_dep ⟨_, _, oldPower, _, _, _, hOldPower, _, hOldPowerLeRemainder, _, _, _, _⟩ :=
      hSteps index hIndex oldExponent coefficient previous hOldExponent hCoefficient hPrevious
    have hOldPowerPower : ℳ.mem oldPower power := by
      rcases hOldPowerLeRemainder with hEqual | hMember
      · simpa [hEqual] using hRemainderPower
      · balance [hPowerOrdinal.transitive]
    balance [Iff.mp, ordinalExponentiation_values_mem_iff, hExponents.1.2]
  have hNewExponentsOrdinalValued : ℳ.IsOrdinalValuedSequence 𝕀 newExponents newLength := by
    refine ⟨hNewExponentsLength, fun index hIndex value hValue => ?_⟩
    rcases (hNewExponentsPairs index value).mp hValue with hOld | ⟨_, hValueEq⟩
    · have hIndexLength := (hExponents.1.1.2.2 index).mpr ⟨value, hOld⟩
      balance [hExponents.1.2]
    · subst value; exact hExponent
  have hNewExponents : ℳ.IsIncreasingOrdinalSequence 𝕀 newExponents newLength := by
    refine ⟨hNewExponentsOrdinalValued, fun left hLeft right hRight hLeftRight lv rv hlv hrv => ?_⟩
    rcases (hNewExponentsPairs left lv).mp hlv with hLeftOld | ⟨hLeftEq, _⟩ <;>
      rcases (hNewExponentsPairs right rv).mp hrv with hRightOld | ⟨hRightEq, _⟩
    · have hLeftLength := (hExponents.1.1.2.2 left).mpr ⟨lv, hLeftOld⟩
      have hRightLength := (hExponents.1.1.2.2 right).mpr ⟨rv, hRightOld⟩
      balance [hExponents.2]
    · subst right; subst rv
      have hLeftLength := (hExponents.1.1.2.2 left).mpr ⟨lv, hLeftOld⟩
      balance [hOldExponentMem]
    · subst left
      have hRightLength := (hExponents.1.1.2.2 right).mpr ⟨rv, hRightOld⟩
      exact False.elim <| ordinal_not_mem_cycle hLengthOrdinal hLeftRight hRightLength
    · subst left; subst right
      exact False.elim <| hLengthOrdinal.wellOrder.linear.irrefl length hLeftRight hLeftRight
  have hNewCoefficients : ℳ.IsSequenceIn 𝕀 newCoefficients newLength ω := by
    refine ⟨hNewLengthOrdinal, hNewCoefficientsLength.2.1, hNewCoefficientsLength.2.2, fun index hIndex => ?_⟩
    obtain_dep ⟨value, hValue⟩ := (hNewCoefficientsLength.2.2 index).mp hIndex
    rcases (hNewCoefficientsPairs index value).mp hValue with hOld | ⟨_, hValueEq⟩
    · have hIndexLength := (coefficientSequence.2.2 index).mpr ⟨value, hOld⟩
      obtain_dep ⟨selected, hSelectedOmega, hSelected⟩ := hCoefficients.2.2.2 index hIndexLength
      have hValueEqSelected := hCoefficients.2.1.2 index value selected hOld hSelected
      subst selected
      exact ⟨value, hSelectedOmega, hValue⟩
    · subst value; exact ⟨quotient, hQuotientOmega, hValue⟩
  have hNewValuesOrdinal : ℳ.IsOrdinalValuedSequence 𝕀 newValues newValueLength := by
    refine ⟨hNewValuesLength, fun index hIndex value hValue => ?_⟩
    rcases (hNewValuesPairs index value).mp hValue with hOld | ⟨_, hValueEq⟩
    · have hIndexNewLength := (hValues.1.2.2 index).mpr ⟨value, hOld⟩
      balance [hValues.2]
    · subst value; exact hα
  have hNewInitial :
      ∃ zero, (∀ member, ¬ ℳ.mem member zero) ∧ ℳ.PairMember 𝕀 zero zero newValues := by
    obtain_dep ⟨zero, hZero, hZeroValue⟩ := hInitial
    exact ⟨zero, hZero, (hNewValuesPairs zero zero).mpr (Or.inl hZeroValue)⟩
  have hNewFinal : ℳ.PairMember 𝕀 newLength α newValues := (hNewValuesPairs newLength α).mpr (Or.inr ⟨rfl, rfl⟩)
  have hLiftPowerBound {oldPower : ℳ.Domain}
      (hOldPowerLeRemainder : oldPower = remainder ∨ ℳ.mem oldPower remainder) :
      oldPower = α ∨ ℳ.mem oldPower α := by
    apply Or.inr
    rcases hPowerLeOrdinal with hPowerEq | hPowerOrdinalOrder
    · subst α
      rcases hOldPowerLeRemainder with hEqual | hMember
      · simpa [hEqual] using hRemainderPower
      · balance [hPowerOrdinal.transitive]
    · rcases hOldPowerLeRemainder with hEqual | hMember
      · subst oldPower; balance [hα.transitive]
      · exact hα.transitive power hPowerOrdinalOrder oldPower
          (hPowerOrdinal.transitive remainder hRemainderPower oldPower hMember)
  have hNewSteps :
      ∀ index, ℳ.mem index newLength →
        ℳ.IsCantorNormalFormStep 𝕀 ω α newExponents newCoefficients newValues index := by
    intro index hIndex
    rcases (hNewLengthSuccessor index).mp hIndex with hIndexLength | hIndexSame
    · intro oldExponent coefficient previous hOldExponent hCoefficient hPrevious
      have hOldExponent' := Structure.pairMember_old_of_append hLengthOrdinal hIndexLength hNewExponentsPairs hOldExponent
      have hCoefficient' := Structure.pairMember_old_of_append hLengthOrdinal hIndexLength hNewCoefficientsPairs hCoefficient
      have hIndexNewLength := (hNewLengthSuccessor index).mpr (Or.inl hIndexLength)
      have hPrevious' := Structure.pairMember_old_of_append hNewLengthOrdinal hIndexNewLength hNewValuesPairs hPrevious
      obtain_dep ⟨hCoefficientNonempty, next, oldPower, monomial, output,
        hNext, hOldPower, hPreviousPower, hOldPowerLeRemainder, hMonomial, hOutput,
        hPowerLeOutput, hNextOutput⟩ :=
        hSteps index hIndexLength oldExponent coefficient previous hOldExponent' hCoefficient' hPrevious'
      exact_pack ⟨hCoefficientNonempty, next, oldPower, monomial, output,
        hNext, hOldPower, hPreviousPower, by balance [hLiftPowerBound],
        hMonomial, hOutput, hPowerLeOutput, (hNewValuesPairs next output).mpr (Or.inl hNextOutput)⟩
    · have hIndexEq := hZF.1.eq_of_same_members index length hIndexSame
      subst index
      intro selectedExponent selectedCoefficient previous hSelectedExponent hSelectedCoefficient hPrevious
      have hSelectedExponentEq :=
        Structure.pairMember_new_eq_of_append hExponents.1.1 hNewExponentsPairs hSelectedExponent
      have hSelectedCoefficientEq :=
        Structure.pairMember_new_eq_of_append coefficientSequence hNewCoefficientsPairs hSelectedCoefficient
      have hPreviousOld := Structure.pairMember_old_of_append
        hNewLengthOrdinal hNewLengthSuccessor.predecessor_mem hNewValuesPairs hPrevious
      have hPreviousEq := hValues.1.2.1.2 length previous remainder hPreviousOld hFinal
      subst selectedExponent; subst selectedCoefficient; subst previous
      exact_pack ⟨hQuotientNonempty, newLength, power, product, α,
        hNewLengthSuccessor, hPower, hRemainderPower, hPowerLeOrdinal,
        hProduct, hDecomposition, hPowerLeOrdinal, hNewFinal⟩
  exact_pack ⟨newLength, newExponents, newCoefficients, newValues,
    hNewLengthOmega, hNewExponents, hNewCoefficients,
    newValueLength, hNewValueLengthSuccessor, hNewValuesOrdinal, hNewInitial, hNewFinal, hNewSteps⟩
/-- 每个序数都有一个对象层有限 Cantor 正规形。 -/
theoremₛ cantorNormalForm_exists
    .. (hZF)
    {𝒞} (𝕀)
    {ω α} (hω hα) :
    ∃ length exponents coefficients values,
      ℳ.IsCantorNormalForm 𝕀
        ω α length exponents coefficients values := by
  let property : ℳ.Domain → Prop := fun current =>
    ∃ length exponents coefficients values,
      ℳ.IsCantorNormalForm 𝕀 ω current length exponents coefficients values
  apply hα.induction property
  · letₛ D := ⟪x ∈ α | ¬ ∃ n e c v, cnfForm(ω, x, n, e, c, v)⟫ using 𝕀 with hD
    exact ⟨D, hD⟩
  · intro current hCurrent hPrevious
    by_cases hCurrentEmpty : ∀ value, ¬ ℳ.mem value current
    · balance [exists_cantorNormalForm_of_empty]
    · have hCurrentNonempty := Classical.not_forall_not.mp hCurrentEmpty
      obtain_dep ⟨exponent, successor, power, successorPower,
        hExponent, hSuccessor, hPower, hSuccessorPower, hPowerLeCurrent, hCurrentSuccessorPower⟩ :=
        ordinalExponentiation_exists_leadingExponent hZF 𝕀 hω hCurrent hCurrentNonempty
      have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
      have hPowerOrdinal := ordinalExponentiation_isOrdinal hZF 𝕀 hωOrdinal hExponent hPower
      have hPowerNonempty := omega_exp_nonempty hZF 𝕀 hω hExponent hPower
      obtain_dep ⟨quotient, remainder, hDivision, _⟩ :=
        ordinalDivision_existsUnique_pair hZF 𝕀 hCurrent hPowerOrdinal hPowerNonempty
      have hRemainderPower := hDivision.2.1
      have hRemainderCurrent : ℳ.mem remainder current := by
        rcases hPowerLeCurrent with hPowerEq | hPowerCurrent
        · simpa [hPowerEq] using hRemainderPower
        · balance [hCurrent.transitive]
      obtain_dep ⟨length, exponents, coefficients, values, hRemainderForm⟩ :=
        hPrevious remainder hRemainderCurrent
      balance [exists_cantorNormalForm_of_remainder]
/-- 同一序数的两套同上界 Cantor 正规形完全相等。 -/
theoremₛ cantorNormalFormBelow_unique
    .. (hZF)
    {𝒞} (𝕀)
    {ω α} (hω hα)
    {bound firstLength firstExponents firstCoefficients firstValues secondLength secondExponents secondCoefficients secondValues} (hFirst hSecond) :
    firstLength = secondLength ∧
      firstExponents = secondExponents ∧
      firstCoefficients = secondCoefficients ∧
      firstValues = secondValues := by
  let property : ℳ.Domain → Prop := fun current =>
    ∀ bound firstLength firstExponents firstCoefficients firstValues
        secondLength secondExponents secondCoefficients secondValues,
      (ℳ.IsCantorNormalFormBelow 𝕀 ω bound current firstLength firstExponents firstCoefficients firstValues ∧
       ℳ.IsCantorNormalFormBelow 𝕀 ω bound current secondLength secondExponents secondCoefficients secondValues) →
      firstLength = secondLength ∧ firstExponents = secondExponents ∧
        firstCoefficients = secondCoefficients ∧ firstValues = secondValues
  have hProperty : property α := by
    apply hα.induction property
    · letₛ D := ⟪x ∈ α |
        ¬ ∀ b n e c v m f d w,
          (cnfBelow(ω, b, x, n, e, c, v) ∧ cnfBelow(ω, b, x, m, f, d, w)) →
          n = m ∧ e = f ∧ c = d ∧ v = w⟫ using 𝕀 with hD
      exact ⟨D, hD⟩
    · intro current hCurrent hPrevious currentBound
        firstLength firstExponents firstCoefficients firstValues
        secondLength secondExponents secondCoefficients secondValues
      rintro ⟨hCurrentFirst, hCurrentSecond⟩
      by_cases hCurrentEmpty : ∀ member, ¬ ℳ.mem member current
      · balance [cantorNormalFormBelow_unique_of_ordinal_empty]
      · have hCurrentNonempty := Classical.not_forall_not.mp hCurrentEmpty
        obtain_dep ⟨firstPreviousLength, firstExponent, firstCoefficient, firstPrevious,
          firstPower, firstSuccessor, firstSuccessorPower,
          firstPreviousExponents, firstPreviousCoefficients, firstPreviousValues,
          _, hFirstLengthSuccessor, hFirstExponentValue, hFirstCoefficientValue, hFirstPreviousValue,
          hFirstExponent, _, _, hFirstPower, hFirstDivision,
          hFirstSuccessor, hFirstSuccessorPower, hFirstPowerLeCurrent, hCurrentFirstSuccessorPower,
          hFirstExponentsRestriction, hFirstCoefficientsRestriction, hFirstValuesRestriction, hFirstPreviousForm⟩ :=
          cantorNormalFormBelow_exists_prefix hZF 𝕀 hω hCurrentNonempty hCurrentFirst
        obtain_dep ⟨secondPreviousLength, secondExponent, secondCoefficient, secondPrevious,
          secondPower, secondSuccessor, secondSuccessorPower,
          secondPreviousExponents, secondPreviousCoefficients, secondPreviousValues,
          _, hSecondLengthSuccessor, hSecondExponentValue, hSecondCoefficientValue, hSecondPreviousValue,
          hSecondExponent, _, _, hSecondPower, hSecondDivision,
          hSecondSuccessor, hSecondSuccessorPower, hSecondPowerLeCurrent, hCurrentSecondSuccessorPower,
          hSecondExponentsRestriction, hSecondCoefficientsRestriction, hSecondValuesRestriction, hSecondPreviousForm⟩ :=
          cantorNormalFormBelow_exists_prefix hZF 𝕀 hω hCurrentNonempty hCurrentSecond
        have hExponentEq : firstExponent = secondExponent := by
          balance [ordinalExponentiation_leadingExponent_unique]
        subst secondExponent
        have hωOrdinal := hω.isOrdinal (ZF.modelsKP hZF)
        have hPowerEq := unique_val_eq
          (ordinalExponentiation_existsUnique hZF 𝕀 hωOrdinal hFirstExponent) hFirstPower hSecondPower
        subst secondPower
        have hPowerOrdinal := ordinalExponentiation_isOrdinal hZF 𝕀 hωOrdinal hFirstExponent hFirstPower
        have hPowerNonempty := omega_exp_nonempty hZF 𝕀 hω hFirstExponent hFirstPower
        obtain_dep ⟨_, _, _, hUniqueDivision⟩ :=
          ordinalDivision_existsUnique_pair hZF 𝕀 hCurrent hPowerOrdinal hPowerNonempty
        have hFirstCoordinates := hUniqueDivision firstCoefficient firstPrevious hFirstDivision
        have hSecondCoordinates := hUniqueDivision secondCoefficient secondPrevious hSecondDivision
        have hCoefficientEq := hFirstCoordinates.1.trans hSecondCoordinates.1.symm
        have hPreviousEq := hFirstCoordinates.2.trans hSecondCoordinates.2.symm
        subst secondCoefficient; subst secondPrevious
        have hPreviousCurrent : ℳ.mem firstPrevious current := by
          have hPreviousPower := hFirstDivision.2.1
          rcases hFirstPowerLeCurrent with hEqual | hMember
          · simpa [hEqual] using hPreviousPower
          · balance [hCurrent.transitive]
        obtain_dep ⟨hPreviousLengthEq, hPreviousExponentsEq, hPreviousCoefficientsEq, hPreviousValuesEq⟩ :=
          hPrevious firstPrevious hPreviousCurrent currentBound
            firstPreviousLength firstPreviousExponents firstPreviousCoefficients firstPreviousValues
            secondPreviousLength secondPreviousExponents secondPreviousCoefficients secondPreviousValues
            ⟨hFirstPreviousForm, hSecondPreviousForm⟩
        subst secondPreviousLength
        have hLengthEq : firstLength = secondLength := by balance [Structure.SuccessorOf.eq, hZF.1]
        subst secondLength
        obtain_dep ⟨_, hFirstExponents, hFirstCoefficients,
          firstValueLength, hFirstValueLengthSuccessor, hFirstValues, _, hFirstFinal, _⟩ := hCurrentFirst
        obtain_dep ⟨_, hSecondExponents, hSecondCoefficients,
          secondValueLength, hSecondValueLengthSuccessor, hSecondValues, _, hSecondFinal, _⟩ := hCurrentSecond
        have hExponentsEq : firstExponents = secondExponents := by
          balance [Structure.IsSequenceOfLength.eq_of_restriction_eq_of_last, hZF.1,
            hFirstExponents.1.1, hSecondExponents.1.1]
        let firstCoefficientSequence := isSequenceIn_isSequenceOfLength hFirstCoefficients
        let secondCoefficientSequence := isSequenceIn_isSequenceOfLength hSecondCoefficients
        have hCoefficientsEq : firstCoefficients = secondCoefficients := by
          balance [Structure.IsSequenceOfLength.eq_of_restriction_eq_of_last hZF.1]
        have hValuesEq : firstValues = secondValues := by
          balance [Structure.IsSequenceOfLength.eq_of_restriction_eq_of_last, hZF.1,
            hFirstValues.1, hSecondValues.1]
        exact ⟨rfl, hExponentsEq, hCoefficientsEq, hValuesEq⟩
  exact hProperty bound firstLength firstExponents firstCoefficients firstValues
    secondLength secondExponents secondCoefficients secondValues ⟨hFirst, hSecond⟩
/-- 同一序数的两套普通 Cantor 正规形完全相等。 -/
theoremₛ cantorNormalForm_unique
    .. (hZF)
    {𝒞} (𝕀)
    {ω α} (hω hα)
    {firstLength firstExponents firstCoefficients firstValues secondLength secondExponents secondCoefficients secondValues} (hFirst :
      ℳ.IsCantorNormalForm 𝕀
        ω α firstLength
        firstExponents firstCoefficients firstValues) (hSecond :
      ℳ.IsCantorNormalForm 𝕀
        ω α secondLength
        secondExponents secondCoefficients secondValues) :
    firstLength = secondLength ∧
      firstExponents = secondExponents ∧
      firstCoefficients = secondCoefficients ∧
      firstValues = secondValues :=
  cantorNormalFormBelow_unique hZF 𝕀 hω hα hFirst hSecond
/-- 有界 Cantor 正规形中的每个系数都非空。 -/
theoremₛ cantorNormalFormBelow_coefficient_nonempty
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {ω bound α length exponents coefficients values
      index coefficient : ℳ.Domain} (hForm :
      ℳ.IsCantorNormalFormBelow 𝕀
        ω bound α length exponents coefficients values) (hIndex : ℳ.mem index length) (hCoefficient :
      ℳ.PairMember 𝕀 index coefficient coefficients) :
    ∃ member, ℳ.mem member coefficient := by
  obtain_dep ⟨_, hExponents, _, valueLength, hValueLengthSuccessor, hValues, _, _, hSteps⟩ := hForm
  obtain_dep ⟨exponent, hExponent⟩ := (hExponents.1.1.2.2 index).mp hIndex
  have hIndexValueLength := hValues.1.1.transitive length hValueLengthSuccessor.predecessor_mem index hIndex
  obtain_dep ⟨previous, hPrevious⟩ := (hValues.1.2.2 index).mp hIndexValueLength
  exact (hSteps index hIndex exponent coefficient previous hExponent hCoefficient hPrevious).1
/-- 每个序数都具有唯一的对象层有限 Cantor 正规形。 -/
theoremₛ cantorNormalForm_existsUnique
    .. (hZF)
    {𝒞} (𝕀)
    {ω α} (hω hα) :
    ∃ length exponents coefficients values,
      ℳ.IsCantorNormalForm 𝕀
          ω α length exponents coefficients values ∧
        ∀ otherLength otherExponents otherCoefficients otherValues,
          ℳ.IsCantorNormalForm 𝕀
              ω α otherLength
              otherExponents otherCoefficients otherValues →
            otherLength = length ∧
              otherExponents = exponents ∧
              otherCoefficients = coefficients ∧
              otherValues = values := by
  obtain_dep ⟨length, exponents, coefficients, values, hForm⟩ := cantorNormalForm_exists hZF 𝕀 hω hα
  exact_pack ⟨length, exponents, coefficients, values, hForm,
    fun otherLength otherExponents otherCoefficients otherValues hOther =>
      by balance [cantorNormalForm_unique]⟩
/--
每个非零序数都具有唯一的有限 Cantor 正规形。
内部指数序列按低到高严格递增，因此反向读取即文献中的严格降序；每个系数都属于
`ω` 且非零。
-/
theoremₛ cantorNormalForm_existsUnique_of_nonempty
    .. (hZF)
    {𝒞} (𝕀)
    {ω α} (hω hα) (hαNonempty : ∃ member, ℳ.mem member α) :
    ∃ length exponents coefficients values,
      ℳ.IsCantorNormalForm 𝕀
          ω α length exponents coefficients values ∧ (∃ index, ℳ.mem index length) ∧ (∀ index, ℳ.mem index length →
          ∃ exponent coefficient,
            ℳ.PairMember 𝕀 index exponent exponents ∧
              ℳ.IsOrdinal exponent ∧
              ℳ.PairMember 𝕀
                index coefficient coefficients ∧
              ℳ.mem coefficient ω ∧
              ∃ member, ℳ.mem member coefficient) ∧
        ∀ otherLength otherExponents otherCoefficients otherValues,
          ℳ.IsCantorNormalForm 𝕀
              ω α otherLength
              otherExponents otherCoefficients otherValues →
            otherLength = length ∧
              otherExponents = exponents ∧
              otherCoefficients = coefficients ∧
              otherValues = values := by
  obtain_dep ⟨length, exponents, coefficients, values, hForm, hUnique⟩ :=
    cantorNormalForm_existsUnique hZF 𝕀 hω hα
  have hLengthNonempty := cantorNormalForm_length_nonempty hZF hαNonempty hForm
  have hForm' := hForm
  obtain_dep ⟨_, hExponents, hCoefficients, _, _, _, _, _, _⟩ := hForm
  refine_pack ⟨length, exponents, coefficients, values, hForm', hLengthNonempty, fun index hIndex => ?_, hUnique⟩
  obtain_dep ⟨exponent, hExponentValue⟩ := (hExponents.1.1.2.2 index).mp hIndex
  obtain_dep ⟨coefficient, hCoefficientOmega, hCoefficientValue⟩ := hCoefficients.2.2.2 index hIndex
  exact_pack ⟨exponent, coefficient, hExponentValue, by balance [hExponents.1.2],
    hCoefficientValue, hCoefficientOmega, by balance [cantorNormalFormBelow_coefficient_nonempty hForm']⟩
end ZF
end SetTheory
end YesMetaZFC
