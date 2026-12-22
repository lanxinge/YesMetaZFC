import YesMetaZFC.SetTheory.Card.PartialImage

/-! # 函数原像与一族原像的大小界 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {A B D E f x y : M.Domain}

/-- f 在 B 上的原像为 A。 -/
set_predicate Ev_preimage_d / ev_preimage_m (f B A) in M using I :=
  ⟪∀ x, x ∈ A ↔ ∃ y ∈ B, Formula.satisfies_orderedPairMem_iff(x,y,f)⟫

theoremₛ ev_preimage_l (Z : M.Models ZF) (fn : M.IsSetFunctionFromTo I f D E) (B : M.Domain) :
    ∃ A, Ev_preimage_d I f B A := by
  obtainₛ A,r := ⟪x ∈ D | ∃ y ∈ B, ⟨x,y⟩[_] ∈ f⟫ using I
  exact ⟨A,fun x => (r x).trans ⟨And.right,fun a =>
    ⟨a.elim fun _ h => fn.input_mem_of_pairMember h.2,a⟩⟩⟩

theoremₛ Ev_preimage_d.mem_l (pre : Ev_preimage_d I f B A) (fn : M.IsSetFunction I f)
    (xy : M.PairMember I x y f) : M.mem x A ↔ M.mem y B := by
  refine (pre x).trans ⟨?_,fun yb => ⟨y,yb,xy⟩⟩
  chaseₛ

theoremₛ Ev_preimage_d.unique_l (e : Extensional M) (a : Ev_preimage_d I f B A)
    (d : Ev_preimage_d I f B D) : A = D :=
  e.eq_of_same_members A D fun x => (a x).trans (d x).symm

/-- 同一个集合的原像唯一。只取某些原像也不增加表的大小。 -/
theoremₛ ev_preimage_bound_l (Z : M.Models ZF) {κ} (ok : M.IsOrdinal κ)
    (size : M.CardinalLessOrEqual I B κ)
    (cover : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ Ev_preimage_d I f y x) :
    M.CardinalLessOrEqual I A κ := by
  obtainₛ U,u := ⟪B ∪ A⟫
  obtainₛ R,_rel,read := ⟪y,x ∈ U | Ev_preimage_d(f,y,x)⟫ using I
  apply ZF.partial_image_l I Z ok size (R := R)
  · exact fun y _ x z _ _ yx yz => ((read y x).mp yx).2.2.unique_l I Z.1 ((read y z).mp yz).2.2
  · intro x xa
    obtain_dep ⟨y,yb,pre⟩ := cover x xa
    exact ⟨y,yb,(read y x).mpr ⟨(u y).mpr (.inl yb),(u x).mpr (.inr xa),pre⟩⟩

end YesMetaZFC.SetTheory
