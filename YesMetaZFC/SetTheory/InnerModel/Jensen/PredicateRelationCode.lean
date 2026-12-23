import YesMetaZFC.SetTheory.InnerModel.ClassComposition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedGap
import YesMetaZFC.SetTheory.InnerModel.OrdinalPresentation

/-! # 相对 Jensen 并类从序数关系认回传递集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {a R T f : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "L" => ZF.models_kpi_l Z

theoremₛ ja_relation_self_l (oa : M.IsOrdinal a) (rel : M.IsSetRelationOn I R a) :
    Ja_member_d R R := by
  haveₛ⟨b,B,ob,lev,ab⟩ := ja_member_ordinal_l Z R oa
  exact ⟨b,B,ob,lev,(ja_value_closed_l L ob lev).relation_l k ab rel⟩

/-- 自身作谓词时，先在支撑的平方上读回关系，再在并类中作良基坍塌。
坍塌唯一性识别出整个传递集。 -/
theoremₛ ja_relation_decode_l (oa : M.IsOrdinal a) (rel : M.IsSetRelationOn I R a)
    (code : Wc_map_d a R T f) : Ja_member_d R T := by
  let N := ja_model_l Z R
  let W := ja_model_zf_l Z R
  let e := (Subtype.val : N.Domain → M.Domain)
  have im := (ja_class_l Z R).inner_l
  haveₛ⟨u,ut⟩ := wc_recover_l W Z e im.inj im.full (a := ⟨a,ja_member_ordinal_l Z R oa⟩)
    (R := ⟨R,ja_relation_self_l Z oa rel⟩) code
  exact ut ▸ u.property

end YesMetaZFC.SetTheory.InnerModel
