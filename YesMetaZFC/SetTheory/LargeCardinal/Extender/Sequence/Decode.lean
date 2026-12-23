import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureQuery
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.TestLevel

/-! # 用被动序列精确回答支撑测度询问
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d γ P x a b A V n t h H D F p u η χ : M.Domain}
variable {L ξ K : M.Domain}

/-- 只用带行号的被动记录回答一次无重复支撑的询问。 -/
set_predicate Eg_answer_d / eg_answer_m (P L X a x) in M :=
  ⟪∃ t ∈ X, rd_entry0_sat_l(L,t,P) ∧ ∃ ξ γ, Rd_quad_d(t,ξ,γ,a,x)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 正回答必给出命中该支撑的测度一集。 -/
theoremₛ Eg_record_d.positive_l (row : Eg_record_d k ω P L d F X)
    (yes : Eg_answer_d P L X a x) : Eg_hit_d F a x := by
  haveₛ⟨_,lx,_⟩ := row.level_l Z
  haveₛ⟨_,_,_,_,_,_,act,read⟩ := row
  haveₛ⟨t,tx,lt,ξ,γ,code⟩ := yes
  haveₛ⟨p,ph,tag⟩ := (read _ tx).mp lt
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,hit⟩ :=
    (act.star_l k ((act _).mp ph).1 tx tag (ja_value_trans_l K lx) code).mp ph
  exact hit

/-- 反过来，命中的测试自动位于源层的测试域。再用片段出现高度
构造四元组，把整个命中判定还原为被动谓词上的一次查询。 -/
theoremₛ Eg_record_d.read_l (hw : M.IsOmega ω) (row : Eg_record_d k ω P L d F X)
    (acc : Ra_acceptable_d k P L) (nw : M.mem n ω) (inj : Co_inj0_d n L a) :
    Eg_answer_d P L X a x ↔ Eg_hit_d F a x := by
  refine ⟨row.positive_l Z,?_⟩
  intro hit
  haveₛ⟨ol,lp,ht,_⟩ := row.level_l Z
  haveₛ⟨A,χ,b,H,data,bound,act,read⟩ := row
  haveₛ⟨xx,ar⟩ := data.test_l k inj.1 hit
  haveₛ⟨γ,Y,j,u,S,idx,_,same,seq,fam⟩ := data
  haveₛ⟨map,fin,_,hull⟩ := idx.recover_l Z hw
  haveₛ⟨og,lx,ly,_,crit,dc,cl,card,num,high,_⟩ := idx
  have good := acc.congr_l Z ol lp same
  haveₛ⟨lim,_,_,_,agree,_⟩ := hull.indexed_floor_l Z hw og ly lx good cl card num map fin crit dc high
  haveₛ⟨lb,V,lv,hv,low⟩ := bound.layer_l Z hw (crit.limit_l Z map) lim lx ht good
  haveₛ⟨D,dv,sp⟩ := (ja_generated_source_l Z hw lb.1 lv low.index).space n nw
  have cx := (ja_value_closed_l K ol lx).1
  have xv := low.subset_l k (ja_value_closed_l K lb.1 lv).1 cx dv xx
    (fun t h => (sp t).mpr (ar t h))
  have trace := fam.trace_l Z seq X
  haveₛ⟨ξ,η,star⟩ := (trace.star_iff_l Z hw map crit lim lx ht og ly agree
    (ol.transitive _ cl) lb lv hv low nw inj xv ar).mp hit
  have ix := ((ht ξ).mp (bound.2.1 _ star.2.1)).1
  have ex := ((ht η).mp star.2.2.1).1
  have ax := rd_finite_seq_mem_l Z hw cx crit.source nw
    (fn0_function_l k (inj.1.mono_target_l (fun _ h => ((ht _).mp h).1)))
  haveₛ⟨t,tag⟩ := rd_quad_exists_l k ξ η a x
  have tx := tag.closed_l k cx ix ex ax xx
  haveₛ⟨p,px,mark⟩ := cx.tag_l k 1 tx
  exact ⟨t,tx,(read _ tx).mpr ⟨p,(act.star_l k px tx mark (ja_value_trans_l K lx) tag).mpr star,
    mark⟩,ξ,η,tag⟩

end YesMetaZFC.SetTheory.LargeCardinal
