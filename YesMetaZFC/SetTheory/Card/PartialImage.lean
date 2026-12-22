import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.Tactic.Witness.Standard

/-! # 集合编码的偏函数的值域界

在指定的矩形内单值就够了。先把有取值的输入分离出来，再在原序数里
取最早原像的编号。空的定义域也适用。
-/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ partial_image_l (Z : M.Models ZF) {A B R κ} (ok : M.IsOrdinal κ)
    (small : M.CardinalLessOrEqual I A κ)
    (single : ∀ x, M.mem x A → ∀ y z, M.mem y B → M.mem z B →
      M.PairMember I x y R → M.PairMember I x z R → y = z)
    (onto : ∀ y, M.mem y B → ∃ x, M.mem x A ∧ M.PairMember I x y R) :
    M.CardinalLessOrEqual I B κ := by
  obtainₛ D,read := ⟪x ∈ A | ∃ y ∈ B, ⟨x,y⟩[_] ∈ R⟫ using I
  obtainₛ (point) f,fn,edge := ⟪x ∈ D ↦ y ∈ B | y ∈ B ∧ ⟨x,y⟩[_] ∈ R⟫ using I
  case unique =>
    balance via []
  obtainₛ _,inc := ⟪D ↪ A⟫ using I via (fun x h => ((read x).mp h).1)
  obtain_dep ⟨_,inj⟩ := small
  apply ordinal_image_bound_l I Z ok (exists_compositionInjection Z I inc inj) fn
  intro y yb
  balance via []

end YesMetaZFC.SetTheory.ZF
