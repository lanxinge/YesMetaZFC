import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureMissing

/-! # 高阶投射的第一个上界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x a r A n z h D F p u w α m E B Q s : M.Domain}
variable {T W G ρ σ τ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

/-- 若本级有任一合法查询，高一级的投射不超过一级存在投射。
否则忽略额外理论，就可以从高一级的整表取回一级缺失截面。 -/
theoremₛ Rth_next_d.first_bound_l (sx : M.MemberSubset σ X) (input : Rg_input_d X D σ w)
    (next : Rth_next_d k ω c X θ D σ G) (ot : M.IsOrdinal θ)
    (pr : Ra_pr1_d k ω c X τ) (high : Rth_project_d θ X G ρ) : M.MemberSubset ρ τ := by
  rcases KP.ordinal_trichotomy_l k (high.ordinal_l ot) pr.1 with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact pr.1.transitive _ lt
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,pr',sub⟩ := ra_pr1_exists_l Z hw hs tr
  have tx : M.MemberSubset τ X := pr'.unique_l k pr ▸ sub
  haveₛ⟨E,out,a,n,F,r,m,s,u,i,code,mw,fn,ux,iw,read⟩ := pr.2.1
  obtainₛ W,law := ⟪x ∈ X | Ssk_wit_d(ω,c,X,u,a,i,s,x)⟫ using I
  have graph : Ra_s1_subset_d I ω c X X W := ⟨a,n,F,r,m,s,u,i,code,mw,fn,ux,iw,law⟩
  have test := (graph.form_l Z hs hw oa lx cl).raise_l input
  haveₛ⟨Q,qx,eq⟩ := test.section_l Z hw oa lx hs cl sx next pr.1 tx (high.2 _ gt)
    (Φ := fun z => M.mem z W)
  have same := Z.1.eq_of_same_members Q E fun z => (eq z).trans ((and_congr_right
    fun h => (law z).trans (and_iff_right (tx _ h))).trans (read z).symm)
  exact (out (same ▸ qx)).elim

omit oa lx hs cl in
/-- 严格低于本级投射的每个界都可作下一次存在块的查询输入。 -/
theoremₛ Rth_level_d.input_l (ot : M.IsOrdinal θ) (lev : Rth_level_d k ω c X θ n D σ)
    (is' : M.mem i σ) (px : M.mem p X) :
    ∃ w T, Rg_input_d X D σ w ∧ Rd_triple_d w i p T ∧ Rth_table_d k ω c X θ n i p T := by
  haveₛ⟨T,tx,hit⟩ := lev.unfold_l.2.1.2 _ is' _ px
  haveₛ⟨w,tag⟩ := pc_triple_exists_l k i p T
  exact ⟨w,T,⟨i,is',p,px,T,tx,hit,tag⟩,tag,((lev.entry_l Z hw ot).mp hit).2.2.2⟩

end YesMetaZFC.SetTheory.InnerModel
