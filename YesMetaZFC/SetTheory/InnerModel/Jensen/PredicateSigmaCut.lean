import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaGraph
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateConstructionTrace

/-! # 混合语言中的谓词截面
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R P x A n z t h D v w B Q T G : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
include Z hs tr

/-- 在带谓词结构中，截取当前谓词是有界操作。 -/
theoremₛ rs_cut_l : Rs_def_d hs (n := 2) (fun v => Ra_cut_d B (v 0) (v 1)) :=
  (rs_rules_l hs).lift (rp_cut_l Z hs tr)

/-- 在混合语言里恢复构造谓词的迹。 -/
theoremₛ Ra_pair_pred_d.cut_formula_l (cl : Ra_closed_d B X) (pair : Ra_pair_pred_d X A P B) :
    Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)) :=
  (rs_rules_l hs).lift ((pair.marker_l k).form_l Z hs tr cl)

end YesMetaZFC.SetTheory.InnerModel
