import YesMetaZFC.SetTheory.Card.Arithmetic.PowerSet
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # 幂集值函数的单个子集编码

特征函数与解柯里化把 D → 𝒫(κ) 编为 κ × D 的子集；D ≤ κ 时，
无限基数的积编号再将代码压入 𝒫(κ)。全部单射都是原模型内部的集合。
-/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 模型内的 `(𝒫 κ)^D ≤ 𝒫 κ`；只需 ZF、无限基数 κ 及 D ≤ κ。 -/
theoremₛ power_function_bound_l (hZF : M.Models ZF) {ω κ D P F}
    (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal I ω κ)
    (small : M.CardinalLessOrEqual I D κ) (power : M.IsPowerSetOf P κ)
    (space : M.IsFunctionSpace I F D P) : M.CardinalLessOrEqual I F P := by
  obtain_dep ⟨z,empty,hz⟩ := hω.1.1
  obtain_dep ⟨o,succ,_⟩ := hω.1.2 z hz
  have ne : z ≠ o := fun eq => empty z (eq.symm ▸ succ.predecessor_mem)
  letₛ G := ⟪D ⟶ (κ ⟶ ({z, o} as two) as B)⟫ using I with nested
  obtainₛ K, product := ⟪κ × D⟫ using I
  obtainₛ H, flat := ⟪K ⟶ two⟫ using I
  obtainₛ Q, powerK := ⟪𝒫(K)⟫
  haveₛ characteristic := equinumerous_powerSet_functionSpace via [hB]
  haveₛ first := equinumerous_functionSpace via [Structure.Equinumerous.refl hZF I D]
  haveₛ second := equinumerous_nestedFunctionSpace via []
  have third := (fillₛ equinumerous_powerSet_functionSpace via [flat]).symm hZF I
  obtainₛ f from (first.trans hZF I second).trans hZF I third
  obtainₛ id, identity := ⟪idₛ(κ)⟫ using I
  obtainₛ j from infinite_product_l I hZF hω hκ ⟨id,identity.1⟩ small product
  balance [exists_compositionInjection, hf.1] via [(fillₛ power_injection_l via [])]

end YesMetaZFC.SetTheory.ZF
