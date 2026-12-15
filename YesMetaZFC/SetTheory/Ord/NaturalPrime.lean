import YesMetaZFC.SetTheory.Ord.PrimePower
import YesMetaZFC.SetTheory.Ord.Arithmetic.Noncommutative
import YesMetaZFC.Tactic.Witness.Let
/-!
# 模型内部自然数的素数算术
本文件承接自然数闭包和序数算术递归，先整理自然数范围内的交换律与整除代数，
再证明 Euclid 引理以及不同素数的正指数幂互异。所有关系仍然使用模型内部的
序数算术关系，不把自然数运算提升为元层的全局函数。
-/
namespace YesMetaZFC
namespace SetTheory
universe u

section Helpers
open Definitional.Project

private theoremₛ ordAdd_eq
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : OrderedPairConvention} {𝕀 : 𝒞.Interpretation ℳ}
    {a b s₁ s₂ : ℳ.Domain} (hb : ℳ.IsOrdinal b)
    (h₁ : ℳ.IsOrdinalAddition 𝕀 s₁ a b) (h₂ : ℳ.IsOrdinalAddition 𝕀 s₂ a b) : s₁ = s₂ :=
  let ⟨_, _, u⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 a hb; (u s₁ h₁).trans (u s₂ h₂).symm

private theoremₛ ordMul_eq
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : OrderedPairConvention} {𝕀 : 𝒞.Interpretation ℳ}
    {a b p₁ p₂ : ℳ.Domain} (hb : ℳ.IsOrdinal b)
    (h₁ : ℳ.IsOrdinalMultiplication 𝕀 p₁ a b) (h₂ : ℳ.IsOrdinalMultiplication 𝕀 p₂ a b) : p₁ = p₂ :=
  let ⟨_, _, u⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 a hb; (u p₁ h₁).trans (u p₂ h₂).symm

private theoremₛ omega_mem_not_mem_of_least
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {ω least x : ℳ.Domain} (hω : ℳ.IsOmega ω) (hLeastMem : ℳ.mem least ω)
    (hxLt : ℳ.mem x least) (hLeast : least = x ∨ ℳ.mem least x) : False := by
  have ho := hω.members_areOrdinals (ZF.modelsKP hZF) least hLeastMem
  rcases hLeast with rfl | hlt
  · exact ho.wellOrder.linear.irrefl least hxLt hxLt
  · exact ho.wellOrder.linear.irrefl least (ho.transitive x hxLt least hlt) (ho.transitive x hxLt least hlt)

variable {ℳ : Structure.{u}} {𝒞 : OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (hE : Extensional ℳ)

private set_predicate existing Structure.IsNaturalDivisor / natDvd_m (ω divisor number) in ℳ using 𝕀, hE :=
  ⟪divisor ∈ ω ∧ ∃ q ∈ ω, ordMul(number, divisor, q)⟫

end Helpers

namespace Structure
/-- 左参数取后继时，自然数加法值也是原值的后继。 -/
theoremₛ natural_add_left_successor
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {ω predecessor successor right previous value : ℳ.Domain} (hω : ℳ.IsOmega ω) (hPredecessor : ℳ.mem predecessor ω)
    (hSuccessor : ℳ.SuccessorOf successor predecessor) (hRight : ℳ.mem right ω) (hPrevious : ℳ.IsOrdinalAddition 𝕀 previous predecessor right)
    (hValue : ℳ.IsOrdinalAddition 𝕀 value successor right) :
    ℳ.SuccessorOf value previous := by
  have hk := ZF.modelsKP hZF
  have hPO := hω.members_areOrdinals hk predecessor hPredecessor
  have hRO := hω.members_areOrdinals hk right hRight
  obtain_dep ⟨one, hOne, _⟩ := hω.exists_ordinalOne_mem
  have hOO := KP.ordinalOne_isOrdinal hk hOne
  obtain_dep ⟨sv, hSV, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 predecessor hOO
  obtain_dep ⟨zero, hZero, hOneSucc⟩ := hOne
  obtain_dep ⟨sp, hSP, hSVSucc⟩ := (ZF.ordinalAddition_successor_iff hZF 𝕀 (Structure.IsOrdinal.of_no_members hZero) hOneSucc).mp hSV
  obtain_dep rfl := ((ZF.ordinalAddition_zero_iff hZF 𝕀 hZero).mp hSP).symm
  obtain_dep rfl := SuccessorOf.eq hZF.1 hSVSucc hSuccessor
  obtain_dep ⟨oneR, hOneR, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 one hRO
  have hOneRSucc := ZF.ordinalAddition_one_isSuccessor_on_omega hZF 𝕀 hω ⟨zero, hZero, hOneSucc⟩ right hRight oneR hOneR
  obtain_dep ⟨ra, hRA, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 predecessor
    (ZF.ordinalAddition_isOrdinal hZF 𝕀 hOO hRO hOneR)
  have hVEq := ZF.ordinalAddition_assoc hZF 𝕀 hPO hOO hRO hSV hOneR hRA hValue
  obtain_dep ⟨cp, hCP, hCSucc⟩ := (ZF.ordinalAddition_successor_iff hZF 𝕀 hRO hOneRSucc).mp (hVEq ▸ hRA)
  exact (ordAdd_eq hZF hRO hCP hPrevious) ▸ hCSucc
/-- 作为后续整除证明的公共接口：自然数加法在模型内部交换。 -/
theoremₛ natural_add_comm
    .. (hZF)
    {𝒞} (𝕀)
    {ω left right first second} (hω) (hLeft : ℳ.mem left ω) (hRight) (hFirst : ℳ.IsOrdinalAddition 𝕀 first left right)
    (hSecond : ℳ.IsOrdinalAddition 𝕀 second right left) :
    first = second := by
  let P : ℳ.Domain → Prop := fun cur =>
    ∀ a b, ℳ.IsOrdinalAddition 𝕀 a left cur → ℳ.IsOrdinalAddition 𝕀 b cur left → a = b
  suffices h : ∀ cur, ℳ.mem cur ω → P cur from h right hRight first second hFirst hSecond
  apply hω.induction P
  · exact letₛ D := ⟪x ∈ ω | ∀ y z, ordAdd(y, left, x) → ordAdd(z, x, left) → y = z⟫ using 𝕀 in ⟨D, hD⟩
  · intro empty hEmpty a b ha hb
    exact ((ZF.ordinalAddition_zero_iff hZF 𝕀 hEmpty).mp ha).trans
      (ZF.ordinalAddition_empty_left hZF 𝕀 hEmpty left (hω.members_areOrdinals (ZF.modelsKP hZF) left hLeft) b hb).symm
  · intro p hp ih s hs a b ha hb
    obtain_dep ⟨ap, hap, has⟩ := (ZF.ordinalAddition_successor_iff hZF 𝕀 (hω.members_areOrdinals (ZF.modelsKP hZF) p hp) hs).mp ha
    obtain_dep ⟨bp, hbp, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 p (hω.members_areOrdinals (ZF.modelsKP hZF) left hLeft)
    have hbs := natural_add_left_successor hZF 𝕀 hω hp hs hLeft hbp hb
    exact SuccessorOf.eq hZF.1 has ((ih ap bp hap hbp).symm ▸ hbs)
/-- 两个自然数分别取后继后，加法值仍可交换。 -/
theoremₛ natural_add_successor_swap
    .. (hZF)
    {𝒞} (𝕀)
    {ω left right leftSuccessor rightSuccessor baseFirst baseSecond first second} (hω hLeft hRight)
    (hLeftSuccessor : ℳ.SuccessorOf leftSuccessor left) (hRightSuccessor : ℳ.SuccessorOf rightSuccessor right)
    (hBaseFirst : ℳ.IsOrdinalAddition 𝕀 baseFirst left right) (hBaseSecond : ℳ.IsOrdinalAddition 𝕀 baseSecond right left)
    (hFirst : ℳ.IsOrdinalAddition 𝕀 first left rightSuccessor) (hSecond : ℳ.IsOrdinalAddition 𝕀 second right leftSuccessor) :
    first = second := by
  have hk := ZF.modelsKP hZF
  have hLO := hω.members_areOrdinals hk left hLeft
  have hRO := hω.members_areOrdinals hk right hRight
  obtain_dep ⟨fp, hFP, hFS⟩ := (ZF.ordinalAddition_successor_iff hZF 𝕀 hRO hRightSuccessor).mp hFirst
  obtain_dep ⟨sp, hSP, hSS⟩ := (ZF.ordinalAddition_successor_iff hZF 𝕀 hLO hLeftSuccessor).mp hSecond
  obtain_dep rfl := ordAdd_eq hZF hRO hFP hBaseFirst
  obtain_dep rfl := ordAdd_eq hZF hLO hSP hBaseSecond
  obtain_dep rfl := natural_add_comm hZF 𝕀 hω hLeft hRight hBaseFirst hBaseSecond
  exact SuccessorOf.eq hZF.1 hFS hSS
/-- 乘法左因子的后继递推在自然数右参数上成立。 -/
theoremₛ natural_mul_left_successor_add
    .. (hZF)
    {𝒞} (𝕀)
    {ω predecessor successor right previous value sum} (hω hPredecessor hSuccessor hRight) (hPrevious : ℳ.IsOrdinalMultiplication 𝕀
      previous predecessor right) (hValue : ℳ.IsOrdinalMultiplication 𝕀
      value successor right) (hSum : ℳ.IsOrdinalAddition 𝕀 sum previous right) :
    value = sum := by
  have hk := ZF.modelsKP hZF
  have hPO := hω.members_areOrdinals hk predecessor hPredecessor
  have hSO := KP.successor_isOrdinal hk hPO hSuccessor
  let P : ℳ.Domain → Prop := fun cur =>
    ∀ a b, ℳ.IsOrdinalMultiplication 𝕀 a successor cur →
      (∃ p, ℳ.IsOrdinalMultiplication 𝕀 p predecessor cur ∧ ℳ.IsOrdinalAddition 𝕀 b p cur) → a = b
  suffices h : ∀ cur, ℳ.mem cur ω → P cur from h right hRight value sum hValue ⟨previous, hPrevious, hSum⟩
  apply hω.induction P
  · exact letₛ D := ⟪x ∈ ω | ∀ y z, ordMul(y, successor, x) → (∃ p, ordMul(p, predecessor, x) ∧ ordAdd(z, p, x)) → y = z⟫ using 𝕀 in ⟨D, hD⟩
  · intro empty hEmpty a b ha ⟨p, hp, hbp⟩
    have haE := (ZF.ordinalMultiplication_zero_iff hZF 𝕀 hSO hEmpty).mp ha
    have hpE := (ZF.ordinalMultiplication_zero_iff hZF 𝕀 hPO hEmpty).mp hp
    have hbE := (ZF.ordinalAddition_zero_iff hZF 𝕀 hEmpty).mp hbp
    exact hZF.1.eq_of_same_members _ _ fun m => iff_of_false (by simp [haE]) (by simp [hbE, hpE])
  · intro cp hCP ih cs hCS a b ha ⟨sp, hsp, hba⟩
    have hCPO := hω.members_areOrdinals hk cp hCP
    have hCSO := KP.successor_isOrdinal hk hCPO hCS
    obtain_dep ⟨fp, hFP, hFA⟩ := (ZF.ordinalMultiplication_successor_iff hZF 𝕀 hSO hCPO hCS).mp ha
    obtain_dep ⟨bp, hBP, hSPA⟩ := (ZF.ordinalMultiplication_successor_iff hZF 𝕀 hPO hCPO hCS).mp hsp
    obtain_dep ⟨mid, hMid, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 bp hCPO
    have hBPO := ZF.ordinalMultiplication_isOrdinal hZF 𝕀 hPO hCPO hBP
    have hPEq := ih fp mid hFP ⟨bp, hBP, hMid⟩
    obtain_dep ⟨i₁, hi₁, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 cp hSO
    obtain_dep ⟨i₂, hi₂, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 predecessor hCSO
    obtain_dep ⟨bc, hBC, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 cp hPO
    obtain_dep ⟨bs, hBS, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 predecessor hCPO
    have hIEq := natural_add_successor_swap hZF 𝕀 hω hCP hPredecessor hCS hSuccessor hBC hBS hi₁ hi₂
    have hi₁O := ZF.ordinalAddition_isOrdinal hZF 𝕀 hCPO hSO hi₁
    obtain_dep ⟨la, hLA, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 bp hi₁O
    obtain_dep ⟨ra, hRA, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 bp (ZF.ordinalAddition_isOrdinal hZF 𝕀 hPO hCSO hi₂)
    have h1 := ZF.ordinalAddition_assoc hZF 𝕀 hBPO hCPO hSO hMid hi₁ hLA (hPEq ▸ hFA)
    have h2 := ZF.ordinalAddition_assoc hZF 𝕀 hBPO hPO hCSO hSPA hi₂ hRA hba
    exact h1.symm.trans ((ordAdd_eq hZF hi₁O hLA (hIEq ▸ hRA)).trans h2)
/-- 两个自然数的模型内部乘法交换。 -/
theoremₛ natural_mul_comm
    .. (hZF)
    {𝒞} (𝕀)
    {ω left right first second} (hω hLeft hRight) (hFirst : ℳ.IsOrdinalMultiplication 𝕀
      first left right) (hSecond : ℳ.IsOrdinalMultiplication 𝕀
      second right left) :
    first = second := by
  have hk := ZF.modelsKP hZF
  have hLO := hω.members_areOrdinals hk left hLeft
  let P : ℳ.Domain → Prop := fun cur =>
    ∀ a b, ℳ.IsOrdinalMultiplication 𝕀 a left cur → ℳ.IsOrdinalMultiplication 𝕀 b cur left → a = b
  suffices h : ∀ cur, ℳ.mem cur ω → P cur from h right hRight first second hFirst hSecond
  apply hω.induction P
  · exact letₛ D := ⟪x ∈ ω | ∀ y z, ordMul(y, left, x) → ordMul(z, x, left) → y = z⟫ using 𝕀 in ⟨D, hD⟩
  · intro empty hEmpty a b ha hb
    have haE := (ZF.ordinalMultiplication_zero_iff hZF 𝕀 hLO hEmpty).mp ha
    have hbE := ZF.ordinalMultiplication_empty_left hZF 𝕀 hEmpty left hLO b hb
    exact hZF.1.eq_of_same_members _ _ fun m => iff_of_false (by simp [haE]) (hbE m)
  · intro p hp ih s hs a b ha hb
    have hPO := hω.members_areOrdinals hk p hp
    obtain_dep ⟨fp, hFP, hFA⟩ := (ZF.ordinalMultiplication_successor_iff hZF 𝕀 hLO hPO hs).mp ha
    obtain_dep ⟨sp, hSP, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 p hLO
    obtain_dep ⟨ss, hSS, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 sp hLO
    have hSEq := natural_mul_left_successor_add hZF 𝕀 hω hp hs hLeft hSP hb hSS
    have hPEq := ih fp sp hFP hSP
    exact (ordAdd_eq hZF hLO (hPEq ▸ hFA) hSS).trans hSEq.symm
/-- 自然数的非零序数除法所产生的商仍属于 `ω`。 -/
theoremₛ nat_div_quotient_mem_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω dividend divisor quotient remainder} (hω) (hDividend : ℳ.mem dividend ω) (hDivisor : ℳ.mem divisor ω)
    (hDivisorNonempty : ∃ member, ℳ.mem member divisor) (hDivision :
      ℳ.IsOrdinalDivision 𝕀
        dividend divisor quotient remainder) :
    ℳ.mem quotient ω := by
  obtain_dep ⟨hQO, hRD, prod, hProd, hDec⟩ := hDivision
  have hDO := hω.members_areOrdinals (ZF.modelsKP hZF) dividend hDividend
  have hDvO := hω.members_areOrdinals (ZF.modelsKP hZF) divisor hDivisor
  have hQP := ZF.ordinalMultiplication_right_eq_or_mem hZF 𝕀 hDvO hDivisorNonempty hQO hProd
  have hPD := ZF.ordinalAddition_left_eq_or_mem hZF 𝕀 (hDvO.mem hRD) hDec
  rcases hQP with rfl | hQP <;> rcases hPD with rfl | hPD
  · exact hDividend
  · exact hω.transitive (ZF.modelsKP hZF) dividend hDividend quotient hPD
  · exact hω.transitive (ZF.modelsKP hZF) prod hDividend quotient hQP
  · exact hω.transitive (ZF.modelsKP hZF) dividend hDividend quotient (hDO.transitive prod hPD quotient hQP)
/-- 自然数整除关系对被除数的右乘封闭。 -/
theoremₛ nat_dvd_mul_right
    .. (hZF)
    {𝒞} (𝕀)
    {ω divisor factor right product} (hω hRight) (hProduct :
      ℳ.IsOrdinalMultiplication 𝕀 product factor right) (hDivides :
      ℳ.IsNaturalDivisor 𝕀 ω divisor factor) :
    ℳ.IsNaturalDivisor 𝕀 ω divisor product := by
  obtain_dep ⟨hDiv, q, hQ, hFac⟩ := hDivides
  have hk := ZF.modelsKP hZF
  have hDO := hω.members_areOrdinals hk divisor hDiv
  have hQO := hω.members_areOrdinals hk q hQ
  have hRO := hω.members_areOrdinals hk right hRight
  obtain_dep ⟨cq, hCQ, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 q hRO
  obtain_dep ⟨cp, hCP, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 divisor
    (ZF.ordinalMultiplication_isOrdinal hZF 𝕀 hQO hRO hCQ)
  have hAssoc := ZF.ordinalMultiplication_assoc hZF 𝕀 hDO hQO hRO hFac hCQ hCP hProduct
  exact ⟨hDiv, cq, ZF.ordinalMultiplication_mem_omega hZF 𝕀 hω hQ hRight hCQ, hAssoc ▸ hCP⟩
/--
若非零自然数同时整除一个和及其左项，则它也整除右余项。
这是 Euclid 最小乘数下降中使用的加法消去律。
-/
theoremₛ nat_dvd_add_right_cancel
    .. (hZF)
    {𝒞} (𝕀)
    {ω divisor left right sum} (hω hDivisorNonempty hLeft hRight)
    (hSum : ℳ.mem sum ω) (hAddition : ℳ.IsOrdinalAddition 𝕀 sum left right) (hDividesLeft : ℳ.IsNaturalDivisor 𝕀 ω divisor left)
    (hDividesSum : ℳ.IsNaturalDivisor 𝕀 ω divisor sum) :
    ℳ.IsNaturalDivisor 𝕀 ω divisor right := by
  obtain_dep ⟨hDiv, lq, hLQ, hLP⟩ := hDividesLeft
  obtain_dep ⟨_, sq, hSQ, hSP⟩ := hDividesSum
  have hk := ZF.modelsKP hZF
  have hDvO := hω.members_areOrdinals hk divisor hDiv
  have hRO := hω.members_areOrdinals hk right hRight
  have hSO := hω.members_areOrdinals hk sum hSum
  have hLQO := hω.members_areOrdinals hk lq hLQ
  have hSQO := hω.members_areOrdinals hk sq hSQ
  have hQOrd : lq = sq ∨ ℳ.mem lq sq := by
    rcases KP.ordinal_trichotomy_l hk hLQO hSQO with h | h | h
    · exact .inl h
    · exact .inr h
    · have hSL := ZF.ordinalMultiplication_isIncreasingOnOrdinals hZF 𝕀 hDvO hDivisorNonempty sq lq hSQO hLQO h sum left hSP hLP
      rcases ZF.ordinalAddition_left_eq_or_mem hZF 𝕀 hRO hAddition with hEq | hLS
      · exact (hSO.wellOrder.linear.irrefl sum (hEq ▸ hSL) (hEq ▸ hSL)).elim
      · have hs := hSO.transitive left hLS sum hSL
        exact (hSO.wellOrder.linear.irrefl sum hs hs).elim
  obtain_dep ⟨zero, hZero, hZeroO⟩ := hω.1.1
  rcases hQOrd with rfl | hQM
  · have hZP : ℳ.IsOrdinalMultiplication 𝕀 zero divisor zero := (ZF.ordinalMultiplication_zero_iff hZF 𝕀 hDvO hZero).mpr hZero
    have hSumEq := ordMul_eq hZF hLQO hSP hLP
    have hREq := ZF.ordinalAddition_right_injective hZF 𝕀 (hω.members_areOrdinals hk left hLeft)
      hRO (Structure.IsOrdinal.of_no_members hZero) (hSumEq ▸ hAddition) ((ZF.ordinalAddition_zero_iff hZF 𝕀 hZero).mpr rfl)
    exact ⟨hDiv, zero, hZeroO, hREq ▸ hZP⟩
  · obtain_dep ⟨rq, hQA, _⟩ := ZF.ordinalAddition_existsUnique_rightRemainder hZF 𝕀 hLQO hSQO hQM
    have hRQO := Structure.IsOrdinalAddition.right_isOrdinal hQA
    have hRQMem : ℳ.mem rq ω := (ZF.ordinalAddition_right_eq_or_mem hZF 𝕀 hLQO hRQO hQA).elim
      (fun h => h ▸ hSQ) (fun h => hω.transitive hk sq hSQ rq h)
    obtain_dep ⟨rp, hRP, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 divisor hRQO
    have hRPO := ZF.ordinalMultiplication_isOrdinal hZF 𝕀 hDvO hRQO hRP
    obtain_dep ⟨dist, hDist, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 left hRPO
    have hDEq := ZF.ordinalMultiplication_add hZF 𝕀 hDvO hLQO hRQO hQA hSP hLP hRP hDist
    have hREq := ZF.ordinalAddition_right_injective hZF 𝕀 (hω.members_areOrdinals hk left hLeft)
      hRO hRPO hAddition (hDEq ▸ hDist)
    exact ⟨hDiv, rq, hRQMem, hREq ▸ hRP⟩
/--
设 `multiplier = blockBase * quotient + remainder`。若 `divisor` 同时整除
`factor * blockBase` 与 `factor * multiplier`，则它也整除
`factor * remainder`。该接口封装 Euclid 下降中的分配律计算。
-/
theoremₛ nat_dvd_mul_remainder
    .. (hZF)
    {𝒞} (𝕀)
    {ω divisor factor blockBase multiplier quotient remainder factorBlock block total} (hω hDivisorNonempty) (hFactor : ℳ.mem factor ω)
    (hBlockBase : ℳ.mem blockBase ω) (hMultiplier : ℳ.mem multiplier ω) (hQuotient : ℳ.mem quotient ω) (hRemainder : ℳ.mem remainder ω) (hFactorBlock :
      ℳ.IsOrdinalMultiplication 𝕀
        factorBlock factor blockBase) (hBlock :
      ℳ.IsOrdinalMultiplication 𝕀
        block blockBase quotient) (hDecomposition :
      ℳ.IsOrdinalAddition 𝕀 multiplier block remainder) (hTotal :
      ℳ.IsOrdinalMultiplication 𝕀
        total factor multiplier) (hDividesFactorBlock :
      ℳ.IsNaturalDivisor 𝕀 ω divisor factorBlock) (hDividesTotal :
      ℳ.IsNaturalDivisor 𝕀 ω divisor total) :
    ∃ remainderProduct,
      ℳ.IsOrdinalMultiplication 𝕀
        remainderProduct factor remainder ∧
      ℳ.IsNaturalDivisor 𝕀 ω divisor remainderProduct := by
  have hk := ZF.modelsKP hZF
  have hFO := hω.members_areOrdinals hk factor hFactor
  have hBO := hω.members_areOrdinals hk blockBase hBlockBase
  have hQO := hω.members_areOrdinals hk quotient hQuotient
  have hRO := hω.members_areOrdinals hk remainder hRemainder
  have hBlkO := ZF.ordinalMultiplication_isOrdinal hZF 𝕀 hBO hQO hBlock
  obtain_dep ⟨fbq, hFBQ, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 factor hBlkO
  obtain_dep ⟨afb, hAFB, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 factorBlock hQO
  have hAssoc := ZF.ordinalMultiplication_assoc hZF 𝕀 hFO hBO hQO hFactorBlock hBlock hFBQ hAFB
  have hDivFBQ : ℳ.IsNaturalDivisor 𝕀 ω divisor fbq :=
    hAssoc ▸ nat_dvd_mul_right hZF 𝕀 hω hQuotient hAFB hDividesFactorBlock
  obtain_dep ⟨rp, hRP, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 factor hRO
  obtain_dep ⟨dist, hDist, _⟩ := ZF.ordinalAddition_existsUnique hZF 𝕀 fbq
    (ZF.ordinalMultiplication_isOrdinal hZF 𝕀 hFO hRO hRP)
  have hDistEq := ZF.ordinalMultiplication_add hZF 𝕀 hFO hBlkO hRO hDecomposition hTotal hFBQ hRP hDist
  have hBlkMem := ZF.ordinalMultiplication_mem_omega hZF 𝕀 hω hBlockBase hQuotient hBlock
  exact ⟨rp, hRP, nat_dvd_add_right_cancel hZF 𝕀 hω hDivisorNonempty
    (ZF.ordinalMultiplication_mem_omega hZF 𝕀 hω hFactor hBlkMem hFBQ)
    (ZF.ordinalMultiplication_mem_omega hZF 𝕀 hω hFactor hRemainder hRP)
    (ZF.ordinalMultiplication_mem_omega hZF 𝕀 hω hFactor hMultiplier hTotal)
    (hDistEq ▸ hDist) hDivFBQ hDividesTotal⟩
namespace IsPrimeInOmega
/--
Euclid 引理：模型内部素数若整除两个自然数的乘积，则整除其中一个因子。
证明选择使 `prime ∣ left * multiplier` 的最小非零乘数。商余分解和上一层的
余项整除引理说明该最小乘数整除所有候选乘数；它因而整除 `prime`，素性迫使它
等于一或 `prime`，而“不整除左因子”的分支排除了一。
-/
theoremₛ nat_prime_dvd_mul
    .. (hZF)
    {𝒞} (𝕀)
    {ω one prime left right product} (hω) (hPrime : ℳ.IsPrimeInOmega 𝕀 ω one prime) (hLeft hRight)
    (hProduct :
      ℳ.IsOrdinalMultiplication 𝕀 product left right) (hDividesProduct :
      ℳ.IsNaturalDivisor 𝕀 ω prime product) :
    ℳ.IsNaturalDivisor 𝕀 ω prime left ∨
      ℳ.IsNaturalDivisor 𝕀 ω prime right := by
  by_cases hDividesLeft : ℳ.IsNaturalDivisor 𝕀 ω prime left
  · exact Or.inl hDividesLeft
  · refine Or.inr ?_
    have hk := ZF.modelsKP hZF
    have hPNe : ∃ m, ℳ.mem m prime := ⟨one, hPrime.one_mem_prime⟩
    have hLO := hω.members_areOrdinals hk left hLeft
    have hPO := hPrime.prime_isOrdinal hZF hω
    letₛ cands := ⟪m ∈ ω | (∃ y, y ∈ m) ∧ ∃ p, ordMul(p, left, m) ∧ Structure.IsNaturalDivisor(ω, prime, p)⟫ using 𝕀 with hCands
    obtain_dep ⟨lp, hLP, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 left hPO
    obtain_dep ⟨pl, hPL, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 prime hLO
    have hDvdLP : ℳ.IsNaturalDivisor 𝕀 ω prime lp :=
      ⟨hPrime.prime_mem_omega, left, hLeft, (natural_mul_comm hZF 𝕀 hω hLeft hPrime.prime_mem_omega hLP hPL) ▸ hPL⟩
    obtain_dep ⟨lm, hLC, hLeast⟩ := (hω.isOrdinal hk).least_eq_l hZF.1
      (fun m hm => ((hCands m).mp hm).1) ⟨prime, (hCands prime).mpr ⟨hPrime.prime_mem_omega, hPNe, lp, hLP, hDvdLP⟩⟩
    obtain_dep ⟨hLMem, hLNe, lProd, hLProd, hDvdLProd⟩ := (hCands lm).mp hLC
    have hLO' := hω.members_areOrdinals hk lm hLMem
    have hLDvd : ∀ m cp, ℳ.mem m ω → ℳ.IsOrdinalMultiplication 𝕀 cp left m →
        ℳ.IsNaturalDivisor 𝕀 ω prime cp → ℳ.IsNaturalDivisor 𝕀 ω lm m := by
      intro m cp hm hCP hDvdCP
      obtain_dep ⟨q, r, hDiv, _⟩ := ZF.ordinalDivision_existsUnique_pair hZF 𝕀 (hω.members_areOrdinals hk m hm) hLO' hLNe
      have hQMem := nat_div_quotient_mem_omega hZF 𝕀 hω hm hLMem hLNe hDiv
      obtain_dep ⟨_, hRL, blk, hBlk, hDec⟩ := hDiv
      have hRMem := hω.transitive hk lm hLMem r hRL
      obtain_dep ⟨rp, hRP, hDvdRP⟩ := nat_dvd_mul_remainder hZF 𝕀 hω hPNe hLeft hLMem hm hQMem hRMem hLProd hBlk hDec hCP hDvdLProd hDvdCP
      have hRE : ∀ x, ¬ ℳ.mem x r := fun x hx =>
        omega_mem_not_mem_of_least hZF hω hLMem hRL (hLeast r ((hCands r).mpr ⟨hRMem, ⟨x, hx⟩, rp, hRP, hDvdRP⟩))
      have hEq := (ZF.ordinalAddition_zero_iff hZF 𝕀 hRE).mp hDec
      exact ⟨hLMem, q, hQMem, hEq ▸ hBlk⟩
    rcases hPrime.only_trivial_divisors lm (hLDvd prime lp hPrime.prime_mem_omega hLP hDvdLP) with rfl | rfl
    · have hLProdEq := ZF.ordinalMultiplication_one_right hZF 𝕀 hLO hPrime.one_is_one hLProd
      exact (hDividesLeft (hLProdEq ▸ hDvdLProd)).elim
    · exact hLDvd right product hRight hProduct hDividesProduct
/-- 模型内部素数不整除一。 -/
theoremₛ nat_prime_not_dvd_one
    .. (hZF) (𝕀) (hω hPrime) :
    ¬ ℳ.IsNaturalDivisor 𝕀 ω prime one := by
  rintro ⟨_, q, hQ, hOneP⟩
  have hk := ZF.modelsKP hZF
  have hPO := hPrime.prime_isOrdinal hZF hω
  have hQO := hω.members_areOrdinals hk q hQ
  by_cases hQE : ∀ m, ¬ ℳ.mem m q
  · have hOE := (ZF.ordinalMultiplication_zero_iff hZF 𝕀 hPO hQE).mp hOneP
    obtain_dep ⟨zero, _, hOneSucc⟩ := hPrime.one_is_one
    exact hOE zero ((hOneSucc zero).mpr (.inr fun _ => Iff.rfl))
  · have hQNe : ∃ m, ℳ.mem m q := Classical.byContradiction fun h => hQE fun m hm => h ⟨m, hm⟩
    obtain_dep ⟨qp, hQP, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 q hPO
    have hEq := natural_mul_comm hZF 𝕀 hω hPrime.prime_mem_omega hQ hOneP hQP
    have hOrd := ZF.ordinalMultiplication_right_eq_or_mem hZF 𝕀 hQO hQNe hPO hQP
    have hQPO := ZF.ordinalMultiplication_isOrdinal hZF 𝕀 hQO hPO hQP
    have hOneQP : ℳ.mem one qp := hOrd.elim (fun h => h ▸ hPrime.one_mem_prime)
      (fun h => hQPO.transitive prime h one hPrime.one_mem_prime)
    exact hQPO.wellOrder.linear.irrefl qp (hEq ▸ hOneQP) (hEq ▸ hOneQP)
/--
若模型内部素数整除一个自然数底数的任意幂，则它整除该底数。
证明选取被整除幂的最小指数，并用 Euclid 引理下降到前一指数。
-/
theoremₛ nat_prime_dvd_base_of_dvd_power
    .. (hZF)
    {𝒞} (𝕀)
    {ω one prime base exponent power} (hω hPrime) (hBase : ℳ.mem base ω)
    (hExponent : ℳ.mem exponent ω) (hPower :
      ℳ.IsOrdinalExponentiation 𝕀 power base exponent) (hDividesPower :
      ℳ.IsNaturalDivisor 𝕀 ω prime power) :
    ℳ.IsNaturalDivisor 𝕀 ω prime base := by
  have hk := ZF.modelsKP hZF
  letₛ cands := ⟪n ∈ ω | ∃ p, ordExp(p, base, n) ∧ Structure.IsNaturalDivisor(ω, prime, p)⟫ using 𝕀 with hCands
  obtain_dep ⟨le, hLC, hLeast⟩ := (hω.isOrdinal hk).least_eq_l hZF.1
    (fun n hn => ((hCands n).mp hn).1) ⟨exponent, (hCands exponent).mpr ⟨hExponent, power, hPower, hDividesPower⟩⟩
  obtain_dep ⟨hLMem, lp, hLP, hDvdLP⟩ := (hCands le).mp hLC
  have hBO := hω.members_areOrdinals hk base hBase
  have hLNe : ∃ m, ℳ.mem m le := Classical.byContradiction fun h => by
    have hLE : ∀ m, ¬ ℳ.mem m le := by simpa only [not_exists] using h
    have hOne := (ZF.ordinalExponentiation_zero_iff hZF 𝕀 hBO hLE).mp hLP
    exact hPrime.nat_prime_not_dvd_one hZF 𝕀 hω
      ((Structure.IsOrdinalOne.eq hZF.1 hOne hPrime.one_is_one) ▸ hDvdLP)
  obtain_dep ⟨pred, hPredMem, hLSucc⟩ := hω.exists_predecessor_of_mem_of_nonempty hZF hLMem hLNe
  obtain_dep ⟨prevP, hPrevP, hLProd⟩ := (ZF.ordinalExponentiation_successor_iff hZF 𝕀 hBO
    (hω.members_areOrdinals hk pred hPredMem) hLSucc).mp hLP
  have hPrevPMem := ZF.ordinalExponentiation_mem_omega hZF 𝕀 hω hBase hPredMem hPrevP
  rcases hPrime.nat_prime_dvd_mul hZF 𝕀 hω hPrevPMem hBase hLProd hDvdLP with hDvdPrev | hDvdBase
  · exact (omega_mem_not_mem_of_least hZF hω hLMem ((hLSucc pred).mpr (.inr fun _ => Iff.rfl))
      (hLeast pred ((hCands pred).mpr ⟨hPredMem, prevP, hPrevP, hDvdPrev⟩))).elim
  · exact hDvdBase
end IsPrimeInOmega
namespace IsPrimePower
/-- 正指数素数幂可被其底素数整除。 -/
theoremₛ prime_dvd_power_of_exponent_nonempty
    {ℳ : Structure.{u}} (hZF)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {ω one power prime exponent : ℳ.Domain} (hω) (hPower : ℳ.IsPrimePower 𝕀 ω one power prime exponent)
    (hExponentNonempty : ∃ member, ℳ.mem member exponent) :
    ℳ.IsNaturalDivisor 𝕀 ω prime power := by
  have hk := ZF.modelsKP hZF
  obtain_dep ⟨pred, hPredMem, hExpSucc⟩ := hω.exists_predecessor_of_mem_of_nonempty hZF hPower.exponent_mem_omega hExponentNonempty
  obtain_dep ⟨prevP, hPrevP, hPProd⟩ := (ZF.ordinalExponentiation_successor_iff hZF 𝕀
    (hPower.prime_is_prime.prime_isOrdinal hZF hω) (hω.members_areOrdinals hk pred hPredMem) hExpSucc).mp hPower.power_spec
  have hPrevPMem := ZF.ordinalExponentiation_mem_omega hZF 𝕀 hω hPower.prime_is_prime.prime_mem_omega hPredMem hPrevP
  obtain_dep ⟨pp, hPP, _⟩ := ZF.ordinalMultiplication_existsUnique hZF 𝕀 prime (hω.members_areOrdinals hk prevP hPrevPMem)
  exact ⟨hPower.prime_is_prime.prime_mem_omega, prevP, hPrevPMem,
    (natural_mul_comm hZF 𝕀 hω hPrevPMem hPower.prime_is_prime.prime_mem_omega hPProd hPP) ▸ hPP⟩
/--
两个正指数素数幂若取值相同，则它们的底素数相同。
双向使用 Euclid 下降后，两边素性将两个底数都压到平凡因子分支。
-/
theoremₛ prime_eq_of_power_eq
    {ℳ : Structure.{u}} (hZF)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {ω one firstPower secondPower firstPrime secondPrime
      firstExponent secondExponent : ℳ.Domain} (hω) (hFirst :
      ℳ.IsPrimePower 𝕀 ω one
        firstPower firstPrime firstExponent) (hSecond :
      ℳ.IsPrimePower 𝕀 ω one
        secondPower secondPrime secondExponent) (hFirstExponentNonempty :
      ∃ member, ℳ.mem member firstExponent) (hSecondExponentNonempty :
      ∃ member, ℳ.mem member secondExponent) (hPowerEq : firstPower = secondPower) :
    firstPrime = secondPrime := by
  have h12 := hFirst.prime_is_prime.nat_prime_dvd_base_of_dvd_power hZF 𝕀 hω
    hSecond.prime_is_prime.prime_mem_omega hSecond.exponent_mem_omega hSecond.power_spec
    (hPowerEq ▸ hFirst.prime_dvd_power_of_exponent_nonempty hZF hω hFirstExponentNonempty)
  have h21 := hSecond.prime_is_prime.nat_prime_dvd_base_of_dvd_power hZF 𝕀 hω
    hFirst.prime_is_prime.prime_mem_omega hFirst.exponent_mem_omega hFirst.power_spec
    (hPowerEq.symm ▸ hSecond.prime_dvd_power_of_exponent_nonempty hZF hω hSecondExponentNonempty)
  rcases hSecond.prime_is_prime.only_trivial_divisors firstPrime h12 with h1 | hEq
  · rcases hFirst.prime_is_prime.only_trivial_divisors secondPrime h21 with h2 | hEq
    · exact h1.trans h2.symm
    · exact hEq.symm
  · exact hEq
/-- 不同素数的正指数幂互异。 -/
theoremₛ power_ne_of_prime_ne
    .. (hZF)
    {𝒞}
    {𝕀}
    {ω one firstPower secondPower firstPrime secondPrime firstExponent secondExponent} (hω hFirst hSecond hFirstExponentNonempty hSecondExponentNonempty) (hPrimeNe : firstPrime ≠ secondPrime) :
    firstPower ≠ secondPower := fun h =>
  hPrimeNe (hFirst.prime_eq_of_power_eq hZF hω hSecond hFirstExponentNonempty hSecondExponentNonempty h)
end IsPrimePower
end Structure
end SetTheory
end YesMetaZFC
