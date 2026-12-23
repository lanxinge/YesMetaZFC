import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAmenableImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAgreementRestriction

/-! # 共尾三角形上的谓词

根处所有截面的像确定目标谓词。在一个交换三角形里，
只要从根到两端的图都保持截面，第三条边也保持截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X A U B Y C f g h : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (cl : Ra_closed_d A X) (co : Ra_cofinal_d Y g) (cy : M.MemberSubset C Y)
    (direct : Ra_fin_map_d k X A Y C g)
include cl co cy direct

theoremₛ Ra_fin_map_d.trace_iff_l (y : M.Domain) :
    M.mem y C ↔ ∃ a b, M.MemberSubset a A ∧ Rd_entry_d a b g ∧ M.mem y b := by
  constructor
  · intro yc
    haveₛ⟨u,v,uv,yv⟩ := co y (cy _ yc)
    haveₛ⟨a,cut⟩ := ra_cut_exists_l k A u
    have ax := cl.2 _ (direct.inject.1.input_mem_of_pairMember uv) a cut
    haveₛ⟨b,_,ab⟩ := direct.inject.1.2.2 a ax
    exact ⟨a,b,fun _ h => (cut.1 _ h).2,ab,(direct.cut uv ab cut).2 _ yv yc⟩
  · rintro ⟨a,b,sub,ab,yb⟩
    have aa : Ra_cut_d A a a := ⟨fun _ h => ⟨h,sub _ h⟩,fun _ h _ => h⟩
    exact ((direct.cut ab ab aa).1 _ yb).2

theoremₛ Ra_fin_map_d.factor_l (ty : M.TransitiveSet Y) (first : Ra_fin_map_d k X A U B f)
    (last : Ra_delta_map_d k U Y h)
    (comm : ∀ ⦃x u y⦄, Rd_entry_d x u f → Rd_entry_d u y h → Rd_entry_d x y g) :
    Ra_fin_map_d k U B Y C h := by
  haveₛ⟨D,dy,out⟩ := last.trace_l Z ty B
  have lift {x y} (xy : Rd_entry_d x y g) : ∃ u, Rd_entry_d x u f ∧ Rd_entry_d u y h := by
    haveₛ⟨u,uu,xu⟩ := first.inject.1.2.2 _ (direct.inject.1.input_mem_of_pairMember xy)
    haveₛ⟨z,_,uz⟩ := last.inject.1.2.2 _ uu
    exact ⟨u,xu,direct.inject.1.1.2 _ _ _ (comm xu uz) xy ▸ uz⟩
  have both : Ra_fin_map_d k X A Y D g := by
    refine ⟨direct.inject,direct.member,direct.transitive,?_,direct.rud⟩
    intro a b x y ax by' cut
    haveₛ⟨u,au,ux⟩ := lift ax
    haveₛ⟨v,bv,vy⟩ := lift by'
    exact out.cut ux vy (first.cut au bv cut)
  exact both.unique_l Z co cl direct dy cy ▸ out

end YesMetaZFC.SetTheory.InnerModel
