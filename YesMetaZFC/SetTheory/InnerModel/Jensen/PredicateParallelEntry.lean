import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelConjunction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformTruth

/-! # 两边同时解释实际次数的理论条目
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j g A h v m B B' A' K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}
include Z lang

/-- 最末行的一条真值仍能在本级提问。这里把同一个问题放到两边解释，
只量化一个条目，不要求两份整表都在相应载体中。 -/
theoremₛ Rj_lang_d.line_l (hw : M.IsOmega ω) (lx : Ra_level_d A' X) (ly : Ra_level_d B' Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y) (low : g.low X) (sub : h.low Y) :
    Rj_def_d sx sy j g h (l := 3) (fun v => Rk_line_d k ω c X g (v 1) (v 2) (v 0))
      (fun v => Rk_line_d k ω e Y h (v 1) (v 2) (v 0)) := by
  obtain ⟨_,oa,ax⟩ := lx
  obtain ⟨_,ob,by'⟩ := ly
  have same := lang.same
  cases g <;> cases h
  · haveₛ⟨φ,s1,hc,read⟩ := ra_mc_formula_l Z hw
    exact Rj_form_d.raise_l Z lang ⟨φ,s1,hc,read oa ax sx cx,read ob by' sy cy⟩
  · cases same
  · cases same
  haveₛ⟨φ,s1,hc,read⟩ := rg_query_formula_l Z hw
  refine Rj_def_d.congr_l (rj_block_l Z sx sy lang.tx lang.ty lang.map.inject.1 (l := 3) s1 hc)
    (fun v inside => ?_) (fun v inside => ?_)
  · exact (read oa ax sx cx low v inside).symm
  exact (read ob by' sy cy sub v inside).symm

end YesMetaZFC.SetTheory.InnerModel
