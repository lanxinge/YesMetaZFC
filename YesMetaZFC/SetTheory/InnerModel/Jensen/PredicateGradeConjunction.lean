import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeRules
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedJoinedQueries

/-! # 合取保持单表查询形式
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R a b A n D v α m B σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n D σ)
include Z hw oa lx ht hs cl layer

theoremₛ Rg_level_d.rules_l : Rdf_closed_d X (fun {_} => Rg_def_d hs D σ) := by
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have wx := sub _ ((height _).mp layer.wide).1
  exact layer.queries_l Z hw oa lx ht hs cl (rs_closed_l hs)
    (fun _ _ vx _ _ => rg_part_def_l Z hs (ja_value_trans_l K lx) wx vx)

/-- 两份普通带参查询共用一个理论输入。 -/
theoremₛ Rg_def_d.and_l {m : Nat} {Φ Ψ : (Fin m → M.Domain) → Prop}
    (a : Rg_def_d hs D σ Φ) (b : Rg_def_d hs D σ Ψ) :
    Rg_def_d hs D σ (fun v => Φ v ∧ Ψ v) :=
  (layer.rules_l Z hw oa lx ht hs cl).conj a b

end YesMetaZFC.SetTheory.InnerModel
