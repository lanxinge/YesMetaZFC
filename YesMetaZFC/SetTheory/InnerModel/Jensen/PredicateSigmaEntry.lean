import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaGraph

/-! # 一级函数图及其取值关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f i x A n D q p u v α B K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R)
variable (hw : M.IsOmega ω)
include Z hs hw

/-- 内部图只要一个成员测试，因而也是允许的一级代表。 -/
theoremₛ rs_internal_l (tr : M.TransitiveSet X) (wx : M.mem f X) :
    Ra_s1_subset_d I ω c X X f := by
  have test : Rs_def_d hs (n := 1) (fun v => M.mem (v 0) f) :=
    rs_delta_l Z hs tr envₛ[f] (by rowₛ) (set! (x f) ⟪x ∈ f⟫) (.mem ..) (by closedₛ)
      (fun _ => Formula.satisfies_mem_iff ..)
  exact test.code_l Z hs hw tr (tr _ wx)

variable (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (amen : Ra_closed_d B X)
include oa lx amen

/-- 取函数值的关系仍为存在式。配对证书本身就是图中的元素。 -/
theoremₛ Ra_s1_subset_d.entry_l (graph : Ra_s1_subset_d I ω c X X f) :
    Rs_def_d hs (n := 2) (fun v => Rd_entry_d (v 0) (v 1) f) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨p,px⟩ := hs.1.2.1
  have test : Rs_def_d hs (n := 3) (fun v => KPair_d M (v 0) (v 1) (v 2)) :=
    rs_delta_l Z hs tr envₛ[p] (by rowₛ) (set! (p i x _) ⟪⌜kpair0_m⌝ₚ(p,i,x)⟫) (kpair0_delta_l ..)
      (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  have mem := (graph.form_l Z hs hw oa lx amen).reindex_l (fun _ => (0 : Fin 3))
  apply (test.and_l mem).exists_l.congr_l
  intro v _
  refine ⟨fun ⟨p,_,key,pf⟩ => ⟨p,key,pf⟩,?_⟩
  rintro ⟨p,key,pf⟩
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := graph
  exact ⟨p,((read _).mp pf).1,key,pf⟩

omit oa lx amen in
/-- 反过来，二元取值关系可定义便能得到函数图本身的内部程序。 -/
theoremₛ rs_graph_l (tr : M.TransitiveSet X) (dx : M.MemberSubset D X)
    (fn : Fn0_d D X f) (entry : Rs_def_d hs (n := 2) (fun v => Rd_entry_d (v 0) (v 1) f))
    (cl : Rd_closed_d X) : Ra_s1_subset_d I ω c X X f := by
  haveₛ⟨u,ux⟩ := hs.1.2.1
  have test : Rs_def_d hs (n := 3) (fun v => KPair_d M (v 2) (v 0) (v 1)) :=
    rs_delta_l Z hs tr envₛ[u] (by rowₛ) (set! (i x p _) ⟪⌜kpair0_m⌝ₚ(p,i,x)⟫) (kpair0_delta_l ..)
      (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  have def' := (test.and_l (entry.reindex_l (fun i => i.castAdd 1))).exists_l.exists_l
  have sub : M.MemberSubset f X := by
    intro p pf
    haveₛ⟨i,id',x,xx,key⟩ := fn.1 _ pf
    exact cl .opair i x i (dx _ id') xx (dx _ id') p (rd_opair_value_l Z.1 key)
  apply Rs_def_d.code_l Z hs hw tr _ sub
  refine def'.congr_l fun v _ => ?_
  constructor
  · rintro ⟨x,xx,i,ix,tag,q,key,qf⟩
    have eq : q = v 0 := I.unique key tag
    exact eq ▸ qf
  intro pf
  haveₛ⟨i,id',x,xx,key⟩ := fn.1 _ pf
  exact ⟨x,xx,i,dx _ id',key,_,key,pf⟩

end YesMetaZFC.SetTheory.InnerModel
