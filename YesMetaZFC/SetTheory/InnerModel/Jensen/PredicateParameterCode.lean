import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterDefault
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamePair

/-! # 低序数程序及其参数支持
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i x a r A n h F p α m B s U W ρ K l : M.Domain}

variable (l : M.Models KP) in
/-- 一个实际的内部程序，连同槽号和取自 U 的有限实参列。
U 可取传递初段，也可直接取一个序数。 -/
set_predicate Rp_key_d / rp_key_m (ω U a i s) in M using l,(kp_pair_l l) :=
  ⟪∃ n F r m, Ss1_formula_d(ω,a,n,F,r) ∧ i ∈ ω ∧ m ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(s,m,U)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include Z hw

theoremₛ Rp_key_d.support_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X) (key : Rp_key_d k ω ρ a i s) :
    ∃ W P, M.mem W X ∧ M.mem P X ∧ Finite_d I ω P ∧ M.MemberSubset P ρ ∧ Ra_ns_d k W P a i s := by
  haveₛ⟨_,_,_,_,code,iw,mw,fn⟩ := key
  exact ja_ns_exists_l Z hw oa lx lim (hw.subset_limitOrdinal k lim) low iw mw code fn

theoremₛ Rp_eval_d.named_l (hs : Spred_d I c X B R)
    (tr : M.TransitiveSet X) (wx : M.mem W X) (name : Ra_ns_d k W P a i s) :
    Rp_eval_d k hs x P p ↔ Rs_run_d hs x p a i s := by
  refine ⟨?_,fun h => ⟨a,tr _ wx _ name.1,i,tr _ wx _ name.2.1,s,tr _ wx _ name.2.2.1,W,wx,name,h⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,other,h⟩
  obtain ⟨rfl,rfl,rfl⟩ := name.unique_l Z hw other
  exact h

end YesMetaZFC.SetTheory.InnerModel
