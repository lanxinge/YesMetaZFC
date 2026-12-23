import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.SecondBlock

/-! # 正次数商保持第二行常值条目
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P a b z H F p η B J L Q U G a' : M.Domain}
variable {ρ σ ν p' K z' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (pr : Ra_pr1_d k ω c X σ) (cut : Eu_cut_d ω X Y d L F J j σ ν kind)
include pr cut

/-- 第二行的常值条目完全一致。一级作用的目标查询域是逐点像的并，
高次作用的查询域是目标第一投射。 -/
theoremₛ Eu_action_d.second_l (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (zz : Rd_entry_d z z' j) :
    Rth_cut_row_d k ω c X σ a p z ↔ Rth_cut_row_d k ω b Y ν a' p' z' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨⟨_,_,⟨_,oa,lx⟩,_,_,_,ob,ly⟩,cl⟩ := uq.level_l Z
  haveₛ⟨_,other,sub⟩ := ra_pr1_exists_l Z hw uq.source.model (ja_value_trans_l K lx)
  have sx : M.MemberSubset σ X := other.unique_l k pr ▸ sub
  haveₛ⟨φ,pr',hc,read⟩ := rth_cut_formula_l Z hw
  have fn := act.elementary.inject.1
  let ρ := envₛ[(smdl_structure_l I (R := R) uq.source.model.1.2.1) | z,a,p]
  let η := envₛ[(smdl_structure_l I (R := S) uq.target.1.2.1) | z',a',p']
  have eq := act.block_l Z pr cut pr' hc ρ η (by rowₛ)
  exact (read oa lx uq.source.model uq.source.amenable sx ρ).symm.trans
    (eq.trans (read ob ly uq.target cl (act.cut_sub_l Z cut) η))

end YesMetaZFC.SetTheory.LargeCardinal
