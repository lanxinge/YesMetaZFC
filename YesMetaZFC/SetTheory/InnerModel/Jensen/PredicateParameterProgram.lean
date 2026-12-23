import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterCode

/-! # 从一级单值程序得到固定参数的纯名字
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i x y a r A n z h F p v α m B s W ρ : M.Domain}
variable {K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

theoremₛ Rp_eval_d.value_l (name : Ra_ns_d k W P a i s) (wx : M.mem W X)
    (px : M.mem p X) (xx : M.mem x X)
    (code : Ss1_formula_d I ω a n F r) (iw : M.mem i ω) :
    Rp_eval_d k hs x P p ↔ Ssk_wit_d I ω c X p a i s x := by
  have tr := ja_value_trans_l K lx
  exact (Rp_eval_d.named_l Z hw hs tr wx name).trans
    (rs_run_iff_l Z hs hw oa lx cl xx px code iw (tr _ wx _ name.2.2.1))

/-- 固定参数的一级生成式给出纯理论生成，赋值列保留次序和重复项。 -/
theoremₛ Ra_r1_gen_d.pure_l (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X)
    (px : M.mem p X) (gen : Ra_r1_gen_d k ω c X ρ p) : Rp_gen_d ω ρ hs .one p := by
  intro y yx
  haveₛ⟨a,n,F,r,i,m,s,code,iw,mw,fn,one⟩ := gen y yx
  haveₛ⟨W,P,wx,Px,fin,sub,name⟩ := ja_ns_exists_l Z hw oa lx lim
    (hw.subset_limitOrdinal k lim) low iw mw code fn
  refine ⟨P,Px,fin,sub,Rp_eval_d k hs,rp_eval_l Z hs (ja_value_trans_l K lx),fun z zx => ?_⟩
  have val := (Rp_eval_d.value_l Z hw oa lx hs cl name wx px zx code iw).trans (one _ zx)
  refine ⟨?_,fun h => ⟨p,px,rfl,val.mpr h⟩⟩
  rintro ⟨v,_,eq,run⟩
  change v = p at eq
  exact val.mp (eq ▸ run)

end YesMetaZFC.SetTheory.InnerModel
