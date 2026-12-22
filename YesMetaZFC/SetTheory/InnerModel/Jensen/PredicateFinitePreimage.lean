import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.FunctionImage

/-! # 有界嵌入下内部有限集的原像

先把嵌入限制到原像集合得到有限界，再用有限枚举说明没有额外的像点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R B β Y δ P d S U j n G H F T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Spred_s0map_d.finite_preimage_l (hw : M.IsOmega ω)
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X) (nt : M.MemberSubset ω X)
    (fg : Rd_entry_d F G j) (fin : Finite_d I ω G) :
    Finite_d I ω F ∧ Ev_image_d I j F G := by
  obtainₛ g,r := ⟪j ↾ F⟫ using I
  have fn := r.isSetFunctionFromTo f.inject.1 (tx F (f.inject.1.input_mem_of_pairMember fg))
  have inj : M.IsSetInjectionFromTo I g F G := by
    refine ⟨⟨fn.1,fn.2.1,?_⟩,fun x y z xz yz =>
      f.inject.2 x y z ((r.2 x z).mp xz).2 ((r.2 y z).mp yz).2⟩
    intro x xf
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x xf
    exact ⟨y,(f.mem_l k sx sy ((r.2 x y).mp xy).2 fg).mp xf,xy⟩
  obtain_dep ⟨n,nw,_,small⟩ := fin
  have bound : Finite_d I ω F := ⟨n,nw,ZF.exists_compositionInjection Z I inj small⟩
  exact ⟨bound,(f.finite_image_l Z hw sx sy tx ty cl nt fg bound).2⟩

end YesMetaZFC.SetTheory.InnerModel
