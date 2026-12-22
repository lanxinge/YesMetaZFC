import YesMetaZFC.SetTheory.FunctionImage
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # 子集的像与单射的反拉

对可用序数编号的集合，取函数像不增大其大小界。
对单射值域中的任一集合，沿图反拉也保持同一个大小界。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {D E f A B μ : M.Domain}
include Z

theoremₛ Ev_image_d.size_l (im : Ev_image_d I f A B) (fn : M.IsSetFunctionFromTo I f D E)
    (ad : M.MemberSubset A D) (om : M.IsOrdinal μ) (small : M.CardinalLessOrEqual I A μ) :
    M.CardinalLessOrEqual I B μ := by
  obtainₛ g,r := ⟪f ↾ A⟫ using I
  exact ZF.range_size_l I Z om small (r.isSetFunctionFromTo fn ad)
    fun y => (im y).trans (exists_congr fun x => (r.2 x y).symm)

theoremₛ ev_pull_l (inj : M.IsSetInjectionFromTo I f D E)
    (onto : ∀ y, M.mem y B → ∃ x, M.PairMember I x y f) :
    ∃ A, M.MemberSubset A D ∧ Ev_image_d I f A B ∧ M.CardinalLessOrEqual I A B := by
  obtainₛ A,r := ⟪x ∈ D | ∃ y ∈ B, ⟨x,y⟩[_] ∈ f⟫ using I
  have ad : M.MemberSubset A D := fun x xa => ((r x).mp xa).1
  have im : Ev_image_d I f A B := by
    intro y
    constructor
    · intro yb
      obtain_dep ⟨x,xy⟩ := onto y yb
      exact ⟨x,(r x).mpr ⟨inj.1.input_mem_of_pairMember xy,y,yb,xy⟩,xy⟩
    · rintro ⟨x,xa,xy⟩
      obtain_dep ⟨_,z,zb,xz⟩ := (r x).mp xa
      exact inj.1.1.2 x z y xz xy ▸ zb
  obtainₛ g,s := ⟪f ↾ A⟫ using I
  have fn := s.isSetFunctionFromTo inj.1 ad
  refine ⟨A,ad,im,g,⟨fn.1,fn.2.1,?_⟩,fun x y z xz yz =>
    inj.2 x y z ((s.2 x z).mp xz).2 ((s.2 y z).mp yz).2⟩
  intro x xa
  obtain_dep ⟨_,y,yb,xy⟩ := (r x).mp xa
  exact ⟨y,yb,(s.2 x y).mpr ⟨xa,xy⟩⟩

theoremₛ ev_finite_pull_l {ω} (inj : M.IsSetInjectionFromTo I f D E)
    (onto : ∀ y, M.mem y B → ∃ x, M.PairMember I x y f) (fin : Finite_d I ω B) :
    ∃ A, M.MemberSubset A D ∧ Ev_image_d I f A B ∧ Finite_d I ω A := by
  obtain_dep ⟨A,ad,im,g,gb⟩ := ev_pull_l I Z inj onto
  obtain_dep ⟨n,nw,h,hn⟩ := fin
  exact ⟨A,ad,im,n,nw,ZF.exists_compositionInjection Z I gb hn⟩

end YesMetaZFC.SetTheory
