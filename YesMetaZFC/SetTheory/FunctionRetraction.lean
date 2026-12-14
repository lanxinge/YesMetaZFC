import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.Tactic.Witness

/-! # 单射的带默认值反向函数

单射像上的原像唯一；像外返回指定点。该构造只需 ZF，不从满射任意选取截面。
-/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ injection_retract_l (hZF : M.Models ZF) {G X Y Z a}
    (hG : M.IsSetInjectionFromTo I G X Y) (hXZ : M.MemberSubset X Z) (ha : M.mem a Z) :
    ∃ F, M.IsSetFunctionFromTo I F Y Z ∧ ∀ x i, M.PairMember I x i G → M.PairMember I i x F := by
  classical
  obtainₛ F, hF, hf := ⟪i ∈ Y ↦ x ∈ Z | ⟨x, i⟩[_] ∈ G ∨ ((¬ ∃ y, ⟨y, i⟩[_] ∈ G) ∧ x = a)⟫ using I
  case total =>
    intro i _
    by_cases h : ∃ y, M.PairMember I y i G
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, (Or.inl hy)⟩
    · exact ⟨a, (Or.inr ⟨h, rfl⟩)⟩
  case unique =>
    intro i _ x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · balance [hG.2]
    · exact (hy.1 ⟨x, hx⟩).elim
    · exact (hx.1 ⟨y, hy⟩).elim
    · exact hx.2.trans hy.2.symm
  case bound =>
    intro i x _ hx
    exact hx.elim (fun hx => hXZ x (hG.1.input_mem_of_pairMember hx)) (fun hx => hx.2.symm ▸ ha)
  exact ⟨F, hF, fun x i hxi => (hf i x).mpr
    ⟨hG.1.output_mem_of_pairMember hxi, (Or.inl hxi)⟩⟩

end YesMetaZFC.SetTheory.ZF
