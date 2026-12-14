import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.Tactic.Witness

/-! # 实际函数图更换有序对约定

只重编码图的有序对，不改变定义域、值或逐点方程。两种约定都须已有实际解释。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 𝒟 : OrderedPairConvention}
  (I : 𝒞.Interpretation M) (J : 𝒟.Interpretation M)

theoremₛ fn_recode_l (hZF : M.Models ZF) {A B F}
    (h : M.IsSetFunctionFromTo I F A B) : ∃ G, M.IsSetFunctionFromTo J G A B ∧
      ∀ x y, M.PairMember J x y G ↔ M.PairMember I x y F := by
  obtainₛ G, fn, graph := ⟪x ∈ A ↦ y ∈ B | ⟨x, y⟩[_] ∈ F⟫
  exact ⟨G, fn, fun x y => (graph x y).trans ⟨And.right, fun v => ⟨h.input_mem_of_pairMember v, v⟩⟩⟩

end YesMetaZFC.SetTheory
