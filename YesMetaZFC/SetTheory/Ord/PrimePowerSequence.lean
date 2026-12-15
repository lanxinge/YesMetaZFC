import YesMetaZFC.SetTheory.Ord.PrimePower
import YesMetaZFC.SetTheory.Ord.FiniteSequenceParsing
/-!
# 素数幂编码序列的模型内部解析
本模块组合素数幂反演与有限序列解析：固定素数底数后，序列每个位置都可唯一恢复
指数；两条序列若具有相同的逐位置指数视图，则其集合编码函数图相等。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- `sequence(index)` 是 `prime ^ exponent` 的模型内部解析关系。 -/
noncomputable def IsPrimePowerAt
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (ω one prime sequence index exponent : ℳ.Domain) : Prop :=
  ∃ power,
    ℳ.PairMember 𝕀 index power sequence ∧
      ℳ.IsPrimePower 𝕀 ω one power prime exponent
/-- `sequence` 是固定素数底数的有限素数幂序列。 -/
noncomputable def IsPrimePowerSequenceOfLength
    {ℳ : Structure.{u}}
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ) (ω one prime sequence length : ℳ.Domain) : Prop :=
  ℳ.IsFiniteSequenceOfLength 𝕀 ω sequence length ∧
    ∀ index,
      ℳ.mem index length →
        ∃ exponent,
          ℳ.IsPrimePowerAt 𝕀 ω one prime sequence index exponent
namespace IsPrimePowerAt
/-- 固定序列位置和素数底数时，解析出的指数唯一。 -/
theoremₛ exponent_unique
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {ω one prime sequence length index first second : ℳ.Domain} (hω : ℳ.IsOmega ω) (hSequence : ℳ.IsFiniteSequenceOfLength 𝕀 ω sequence length)
    (hFirst : ℳ.IsPrimePowerAt 𝕀 ω one prime sequence index first) (hSecond : ℳ.IsPrimePowerAt 𝕀 ω one prime sequence index second) :
    first = second := by
  obtain_dep ⟨firstPower, hFirstValue, hFirstPower⟩ := hFirst
  obtain_dep ⟨secondPower, hSecondValue, hSecondPower⟩ := hSecond
  balance [hFirstPower.exponent_eq_of_power_eq, hSequence.2.2.1.2]
end IsPrimePowerAt
namespace IsPrimePowerSequenceOfLength
/-- 素数幂序列每个有效位置的指数存在且唯一。 -/
theoremₛ exponent_existsUnique
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {ω one prime sequence length index : ℳ.Domain} (hω : ℳ.IsOmega ω) (hSequence :
      ℳ.IsPrimePowerSequenceOfLength 𝕀 ω one prime sequence length) (hIndex : ℳ.mem index length) :
    ∃ exponent,
      ℳ.IsPrimePowerAt 𝕀 ω one prime sequence index exponent ∧
        ∀ other,
          ℳ.IsPrimePowerAt 𝕀 ω one prime sequence index other →
            other = exponent := by
  obtain_dep ⟨exponent, hExponent⟩ := hSequence.2 index hIndex
  refine ⟨exponent, hExponent, fun other hOther => ?_⟩
  balance [Eq.symm, hExponent.exponent_unique, hSequence.1]
/-- 相同逐位置指数视图唯一决定整条素数幂序列。 -/
theoremₛ sequence_unique_of_exponents
    {ℳ : Structure.{u}} (hZF)
    {𝒞 : Definitional.Project.OrderedPairConvention}
    {𝕀 : 𝒞.Interpretation ℳ}
    {ω one prime first second length : ℳ.Domain} (hω) (hFirst :
      ℳ.IsPrimePowerSequenceOfLength 𝕀 ω one prime first length) (hSecond :
      ℳ.IsPrimePowerSequenceOfLength 𝕀 ω one prime second length) (hExponents : ∀ index exponent,
      ℳ.IsPrimePowerAt 𝕀 ω one prime first index exponent ↔
        ℳ.IsPrimePowerAt 𝕀 ω one prime second index exponent) :
    first = second := by
  have side {a b} (ha : ℳ.IsPrimePowerSequenceOfLength 𝕀 ω one prime a length)
      (h : ∀ index exponent, ℳ.IsPrimePowerAt 𝕀 ω one prime a index exponent →
        ℳ.IsPrimePowerAt 𝕀 ω one prime b index exponent)
      {index value} (hv : ℳ.PairMember 𝕀 index value a) : ℳ.PairMember 𝕀 index value b := by
    have hIndex := (ha.1.2.2.2 index).mpr ⟨value, hv⟩
    obtain_dep ⟨exponent, firstPower, hFirstPowerValue, hFirstPower⟩ := ha.2 index hIndex
    obtain_dep ⟨secondPower, hSecondPowerValue, hSecondPower⟩ :=
      h index exponent ⟨firstPower, hFirstPowerValue, hFirstPower⟩
    have hValueEq : value = firstPower := by balance [ha.1.2.2.1.2]
    have hPowerEq : firstPower = secondPower := by balance [hFirstPower.power_unique]
    exact hValueEq ▸ hPowerEq ▸ hSecondPowerValue
  exact hFirst.1.eq_of_pairMember_iff hZF.1 hSecond.1 fun index value =>
    ⟨side hFirst (fun i e => (hExponents i e).mp),
     side hSecond (fun i e => (hExponents i e).mpr)⟩
end IsPrimePowerSequenceOfLength
end Structure
end SetTheory
end YesMetaZFC
