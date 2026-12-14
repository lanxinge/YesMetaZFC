import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.Tactic.Witness.Standard

/-! # 模型内函数在指定子集上的像
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_image_d / ev_image_m (f A B) in M using I :=
  ⟪∀ y, y ∈ B ↔ ∃ x ∈ A, Formula.satisfies_orderedPairMem_iff(x, y, f)⟫

theoremₛ ev_image_l (h : M.Models ZF) {D E f A} (fn : M.IsSetFunctionFromTo I f D E) (ad : M.MemberSubset A D) :
    ∃ B, Ev_image_d I f A B := by
  obtainₛ g, hg := ⟪f ↾ A⟫ using I
  have gt := hg.isSetFunctionFromTo fn ad
  obtainₛ B, hB := ⟪ranₛ(g)⟫
  exact ⟨B, fun y => (hB y).trans (exists_congr fun x => hg.2 x y)⟩

namespace Ev_image_d
variable {A B D E f : M.Domain} (im : Ev_image_d I f A B)

theoremₛ unique_l (ext : Extensional M) {T} (u : Ev_image_d I f A B) (other : Ev_image_d I f A T) : B = T :=
  ext.eq_of_same_members B T fun x => (u x).trans (other x).symm

include im

theoremₛ sub_l (fn : M.IsSetFunctionFromTo I f D E) : M.MemberSubset B E := by
  intro y yb
  obtain_dep ⟨_, _, xy⟩ := (im y).mp yb
  exact fn.output_mem_of_pairMember xy

theoremₛ finite_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (fn : M.IsSetFunctionFromTo I f D E) (ad : M.MemberSubset A D) (fin : Finite_d I ω A) :
    Finite_d I ω B := by
  obtainₛ g, res := ⟪f ↾ A⟫ using I
  have h := res.isSetFunctionFromTo fn ad
  have into : M.IsSetFunctionFromTo I g A B := by
    refine ⟨h.1,h.2.1,fun x xa => ?_⟩
    obtain_dep ⟨y, _, xy⟩ := h.2.2 x xa
    exact ⟨y,(im y).mpr ⟨x, (res.2 x y).mp xy⟩, xy⟩
  exact ZF.finite_image_l I Z hw fin into fun y yb => by
    obtain_dep ⟨x, xa, xy⟩ := (im y).mp yb
    exact ⟨x,xa,(res.2 x y).mpr ⟨xa,xy⟩⟩

end Ev_image_d

end YesMetaZFC.SetTheory
