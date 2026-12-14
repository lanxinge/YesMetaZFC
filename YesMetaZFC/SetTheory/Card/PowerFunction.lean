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
  obtainₛ two, digits := ⟪{z, o}⟫
  obtainₛ B, binary := ⟪κ ⟶ two⟫ using I
  obtainₛ G, nested := ⟪D ⟶ B⟫ using I
  obtainₛ K, product := ⟪κ × D⟫ using I
  obtainₛ H, flat := ⟪K ⟶ two⟫ using I
  obtainₛ Q, powerK := ⟪𝒫(K)⟫
  have characteristic := equinumerous_powerSet_functionSpace hZF I power digits ne binary
  have first := equinumerous_functionSpace hZF I space nested
    (Structure.Equinumerous.refl hZF I D) characteristic
  have second := equinumerous_nestedFunctionSpace hZF I binary nested product flat
  have third := (equinumerous_powerSet_functionSpace hZF I powerK digits ne flat).symm hZF I
  obtain ⟨f,hf⟩ := (first.trans hZF I second).trans hZF I third
  obtainₛ id, identity := ⟪idₛ(κ)⟫ using I
  obtain ⟨j,hj⟩ := infinite_product_l I hZF hω hκ ⟨id,identity.1⟩ small product
  obtain ⟨k,hk⟩ := power_injection_l I hZF powerK power hj
  balance [exists_compositionInjection, hf.1]

end YesMetaZFC.SetTheory.ZF
