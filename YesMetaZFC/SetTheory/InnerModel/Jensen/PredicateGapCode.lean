import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedGap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInjection
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 首个遗漏关系出现之前的传递集编码
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {R η L a X Y T f i : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 单射的值域和拉回的隶属矩阵都没有越过 η。枚举本身无需预先在小层中。 -/
theoremₛ Ra_first_gap_d.code_l (gap : Ra_first_gap_d R η L a X Y)
    (ie : M.mem i η) (tr : M.TransitiveSet T) (tx : M.mem T X) (fx : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f T i) :
    ∃ D P g, M.MemberSubset D i ∧ M.mem D L ∧ M.mem P L ∧ Wc_iso_d D P T g := by
  have cl := (ja_value_closed_l K gap.ordinal gap.level).1
  obtain_dep ⟨D,dx,ran⟩ := cl.exists_l k .range fx fx fx
  have fn := fn0_of_function_l k inj.1
  have fd := fn.retarget_l (C := D) (fun x y xy => (ran y).mpr ⟨x,xy⟩)
  have bij : M.IsSetBijectionFromTo I f T D :=
    ⟨⟨fn0_function_l k fd,inj.2⟩,fun y yd => ((ran y).mp yd).imp fun x xy => ⟨(fn.bound_l xy).1,xy⟩⟩
  have di : M.MemberSubset D i := fun y yd =>
    ((ran y).mp yd).elim fun _ xy => (fn.bound_l xy).2
  obtain_dep ⟨g,gx,b,_⟩ := ja_inverse_bij_l Z gap.ordinal gap.level tx dx fx bij
  have fg := fn0_of_function_l k b.1.1
  have gt : Rd_fun_d .range g g g T := fun x =>
    ⟨fun xt => (b.2 x xt).imp fun _ h => h.2,fun ⟨_,ix⟩ => (fg.bound_l ix).2⟩
  obtain_dep ⟨Q,qx,sq⟩ := ja_prod_l k cl dx dx
  obtain_dep ⟨P,px,pq,edge⟩ := ja_image_edge_l Z gap.ordinal gap.level dx gx fg gt qx sq
  have pl := gap.old ie px (((ra_bounded_iff_l sq).mpr (.inr pq)).mono_l di)
  exact ⟨D,P,g,di,gap.old ie dx (.inl di),pl,tr,fg,b.2,
    fun j _ n _ x _ => b.1.2 j n x,fun _ _ _ _ _ _ _ _ => edge⟩

end YesMetaZFC.SetTheory.InnerModel
