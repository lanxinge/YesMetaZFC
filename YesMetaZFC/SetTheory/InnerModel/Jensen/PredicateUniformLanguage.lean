import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedProjection

/-! # 检验名字所需的两种语言
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d i A n z p v α η m B K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    {g : Ru_kind M} (ready : Ru_ready_d k ω c X d g)
include Z hw oa lx hs cl ready

theoremₛ Ru_ready_d.pure_rules_l : Rdf_pure_d hs (fun {_} => Ru_def_d hs g) := by
  refine ⟨ready.rules_l Z hw oa lx hs cl,?_⟩
  exact fun form => ready.first_l Z hw oa lx hs ((rs_rules_l hs).lift form)

theoremₛ Ru_ready_d.fixed_pure_l (p : M.Domain) :
    Rdf_pure_d hs (fun {_} => Rz_def_d hs ω p g) := by
  haveₛ⟨z,zx⟩ := hs.1.2.1
  exact ⟨ready.fixed_rules_l Z hw oa lx hs cl p,
    fun form => ready.fixed_first_l Z hw oa lx hs (form.fixed_l Z hw (ja_nat_subset_l Z hw lx zx))⟩

end YesMetaZFC.SetTheory.InnerModel
