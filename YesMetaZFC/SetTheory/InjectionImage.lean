import YesMetaZFC.SetTheory.FunctionImage
import YesMetaZFC.SetTheory.FunctionPreimage

/-! # 单射的像与原像

限制到任意定义域子集，单射给出到其像的双射。对值域之外的集合取原像时，
只能断言一个方向的大小界。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  (Z : M.Models ZF) {D E f A B : M.Domain} (inj : M.IsSetInjectionFromTo I f D E)
include Z inj

theoremₛ Ev_image_d.equiv_l (ad : M.MemberSubset A D) (im : Ev_image_d I f A B) :
    M.Equinumerous I A B := by
  obtainₛ g,s := ⟪f ↾ A⟫ using I
  have fn := s.isSetFunctionFromTo inj.1 ad
  refine ⟨g,⟨⟨fn.1,fn.2.1,?_⟩,fun x y z xz yz =>
    inj.2 x y z ((s.2 x z).mp xz).2 ((s.2 y z).mp yz).2⟩,?_⟩
  · intro x xa
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x xa
    exact ⟨y,(im y).mpr ⟨x,(s.2 x y).mp xy⟩,xy⟩
  · exact fun y yb => ((im y).mp yb).imp fun x h => ⟨h.1,(s.2 x y).mpr h⟩

theoremₛ Ev_preimage_d.size_l {κ} (pre : Ev_preimage_d I f B A) (small : M.CardinalLessOrEqual I B κ) :
    M.CardinalLessOrEqual I A κ := by
  have ad : M.MemberSubset A D := fun x xa =>
    ((pre x).mp xa).elim fun _ h => inj.1.input_mem_of_pairMember h.2
  obtain_dep ⟨C,im⟩ := ev_image_l I Z inj.1 ad
  have cb : M.MemberSubset C B := by
    intro y yc
    obtain_dep ⟨x,xa,xy⟩ := (im y).mp yc
    exact (pre.mem_l I inj.1.1 xy).mp xa
  obtain_dep ⟨_,a⟩ := im.equiv_l I Z inj ad
  obtainₛ _,b := ⟪C ↪ B⟫ using I via cb
  obtain_dep ⟨_,c⟩ := small
  obtain_dep ⟨_,d⟩ := ZF.exists_compositionInjection Z I b c
  exact ZF.exists_compositionInjection Z I a.1 d

end YesMetaZFC.SetTheory
