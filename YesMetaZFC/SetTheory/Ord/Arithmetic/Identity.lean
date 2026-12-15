import YesMetaZFC.SetTheory.Ord.Arithmetic.Closure
/-!
# 序数算术的单位律
本文件证明序数加法的左单位律与序数乘法的右单位律。两者同时服务于正规性和后续
代数律，因此位于 `Normal` 与 `Algebra` 之前的公共层。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Definitional
namespace Project
namespace BinarySchema
/-- 忽略固定参数、把每个输入映到自身的恒等类关系。 -/
private noncomputable def ordinalIdentity : BinarySchema 1 where
  code := closedₛ Formula.extensionalEq (.bound 1) (.bound 0)
private theoremₛ denote_ordinalIdentity_iff
    {ℳ : Structure.{u}} (hExt : Extensional ℳ) (env : Env ℳ 1) (input output : ℳ.Domain) :
    ordinalIdentity.denote env input output ↔ input = output := by
  simp only [schema_read, ordinalIdentity, Formula.satisfies_extensionalEq_iff_eq hExt]
  rfl
end BinarySchema
end Project
end Definitional
namespace ZF
/-- 空序数作为左加数时，任意序数加法值等于右加数。 -/
theoremₛ ordinalAddition_empty_left
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {left : ℳ.Domain} (hLeftEmpty : ∀ value, ¬ ℳ.mem value left) :
    ∀ right, ℳ.IsOrdinal right →
      ∀ sum,
        ℳ.IsOrdinalAddition 𝕀 sum left right →
          sum = right := by
  let env : Env ℳ 1 := {
    bound := fun _ => left
    free := fun _ => Classical.choice ℳ.nonempty
  }
  have hRelation : (Definitional.Project.BinarySchema.ordinalAddition 𝒞).denote env =
        fun right sum => ℳ.IsOrdinalAddition 𝕀 sum left right := by
    funext right sum
    exact propext (by simpa [env] using
      Definitional.Project.BinarySchema.denote_ordinalAddition_iff 𝕀 hZF.1 env right sum)
  have hId (x : ℳ.Domain) : Definitional.Project.BinarySchema.ordinalIdentity.denote env x x :=
    (Definitional.Project.BinarySchema.denote_ordinalIdentity_iff hZF.1 env x x).mpr rfl
  have hAgreement :=
    agreeOnOrdinals_of_progressive hZF env (Definitional.Project.BinarySchema.ordinalAddition 𝒞)
      Definitional.Project.BinarySchema.ordinalIdentity (fun α hα hPrevious
          sum identityValue hSum hIdentity => by
        rw [hRelation] at hPrevious hSum
        have hIdentityEq : α = identityValue := by
          balance [Iff.mp, Definitional.Project.BinarySchema.denote_ordinalIdentity_iff, hZF.1]
        rcases hα.classify hZF.1 with hEmpty | ⟨predecessor, hPredecessorOrdinal, hSuccessor⟩ | hLimit
        · have hSumEq := (ordinalAddition_zero_iff hZF 𝕀 hEmpty).mp hSum
          have hLeftEq : left = α := by balance [hZF.1.eq_of_empty_l]
          balance [hSumEq.trans, hLeftEq.trans]
        · obtain_dep ⟨previous, hPreviousValue, hSumSuccessor⟩ :=
            (ordinalAddition_successor_iff hZF 𝕀 hPredecessorOrdinal hSuccessor).mp hSum
          have hPredecessorMem : ℳ.mem predecessor α := (hSuccessor predecessor).mpr (Or.inr fun _ => Iff.rfl)
          obtain rfl := hPrevious predecessor hPredecessorMem previous predecessor hPreviousValue (hId predecessor)
          balance [Eq.trans, Structure.SuccessorOf.eq, hZF.1]
        · obtain_dep ⟨range, hRange, hUnion⟩ := (ordinalAddition_limit_iff hZF 𝕀 hLimit).mp hSum
          have hSumEq : sum = α := by
            apply hZF.1.eq_of_same_members
            intro value
            refine ⟨fun hValue => ?_, fun hValue => ?_⟩
            · obtain_dep ⟨rangeValue, hRangeValue, hValueRange⟩ := (hUnion value).mp hValue
              obtain_dep ⟨index, hIndex, hIndexValue⟩ := (hRange rangeValue).mp hRangeValue
              obtain rfl := hPrevious index hIndex rangeValue index hIndexValue (hId index)
              balance [hLimit.1.transitive]
            · obtain_dep ⟨larger, hLarger, hValueLarger⟩ := hLimit.2.2 value hValue
              obtain_dep ⟨largerValue, hLargerValue, _⟩ :=
                ordinalAddition_existsUnique hZF 𝕀 left (hLimit.1.mem hLarger)
              obtain rfl := hPrevious larger hLarger largerValue larger hLargerValue (hId larger)
              exact (hUnion value).mpr ⟨largerValue, (hRange largerValue).mpr ⟨largerValue, hLarger, hLargerValue⟩, hValueLarger⟩
          balance [hSumEq.trans])
  intro right hRight sum hSum
  rw [hRelation] at hAgreement
  exact hAgreement right hRight sum right hSum (hId right)
/-- 乘以序数一保持原序数。 -/
theoremₛ ordinalMultiplication_one_right
    .. (hZF)
    {𝒞} (𝕀)
    {product left one} (hLeft : ℳ.IsOrdinal left) (hOne : ℳ.IsOrdinalOne one) (hProduct :
      ℳ.IsOrdinalMultiplication 𝕀 product left one) :
    product = left := by
  obtain_dep ⟨zero, hZero, hSuccessor⟩ := hOne
  obtain_dep ⟨previous, hPrevious, hProductAddition⟩ :=
    (ordinalMultiplication_successor_iff hZF 𝕀 hLeft (Structure.IsOrdinal.of_no_members hZero)
      hSuccessor).mp hProduct
  balance [ordinalAddition_empty_left, Iff.mp, ordinalMultiplication_zero_iff]
end ZF
end SetTheory
end YesMetaZFC
