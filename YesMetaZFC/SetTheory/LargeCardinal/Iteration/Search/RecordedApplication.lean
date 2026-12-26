import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RecordedBoundary
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedAdmission
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredecessorTests
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedFailure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CutSigma

/-! # 从记录直接构造迭代后继
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ f P P' i a b r A V n z h : M.Domain}
variable {H D D' F F' q p u α β η μ E B J L Q T U W G N ξ : M.Domain}
variable {T' V' A' S₀ H₀ S' θ L' G' T₀ R' G₀ G₁ O C O' R₀ R₁ Z₀ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (stage : Itq_tree_d Z ω c z A α T O G R P)
    (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include stage root lim lx acc

/-- 从被动记录构造后继。前驱有新测试时在最大一致段定位首次缺表级，
计算零次商，正次数时再计算一级商。
整层施加若失败，把实际直极限下降列和同一支撑商的失败见证一并留下。 -/
theoremₛ Itq_tree_d.apply_l (succ : M.SuccessorOf α ξ) (node : Itp_node_d O P ξ N B)
    (inside : M.mem L N) (row : Eg_record_d k ω B L d F Y)
    (late : ∀ r U, M.mem r ξ → Itp_length_d R r U → M.mem U L) :
    Ra_number_d d N L ∨ Itq_full_d k ω O R P ξ d ∨
    ∃ i b V S D, Itp_parent_d ω T O G R ξ d i ∧ Rd_entry_d i b O ∧ Smem_d I b V S ∧
    Itp_node_d O P i V D ∧
    ((∃ r C η a U W θ H G₀ R₀, Itq_extra_d k ω O G R P i V B N d r D C η a U W ∧
      Eg_floor_d D B N d a U θ H ∧ (Eg_unreadable_d k ω A β ∨ Eg_evaluated_d k ω D N a U W d θ H L F G₀ R₀) ∧
      Ew_raw_d ω d L U U F G₀ R₀ ∧ Ew_source_d k ω d L U F ∧
      (Ew_failure_d k ω d L F H N U G₀ R₀ ∨ ∃ Z₀ J₀ j, Ew_action_d k ω D U d L F G₀ R₀ Z₀ J₀ j)) ∨
    (∃ J U H A' p T₀ R₀ q e C S₀ f, Ep_system_d I ω d L V S F J U H A' p T₀ R₀ ∧
      Di_limit_d A' p T₀ R₀ q C S₀ ∧ Smdl_d I e C S₀ ∧ Fn0_d ω C f ∧ Wf_desc_d S₀ f ∧
      ∃ η θ H₀ G₁ R₁, Eg_floor_d D B N d η V θ H₀ ∧ Ew_raw_d ω d L V V F G₁ R₁ ∧
        Ew_source_d k ω d L V F ∧ Ew_failure_d k ω d L F H₀ N V G₁ R₁ ∧
        ((M.mem i ξ ∧ ¬ M.mem F V) ∨ Itq_top_d k ω β X G z i V d θ L F)) ∨
    ∃ γ T' O' G' R' P' e h p, Itq_tree_d Z ω c z A γ T' O' G' R' P' ∧
      It_extension_d α ξ i T O G R γ T' O' G' R' ∧
      Rd_entry_d α e O' ∧ It_map_d G' i α h ∧ It_ultra_d I ω d L F b e h ∧
      Rd_entry_d ξ p R' ∧ It_payload_d p d L F) := by
  by_cases small : Ra_number_d d N L
  · exact .inl small
  right
  by_cases repeat' : Itq_full_d k ω O R P ξ d
  · exact .inl repeat'
  right
  have tree := stage.stage.tree
  have models := stage.stage.models
  have sel := stage.stage.selected
  have xa := succ.predecessor_mem
  have za := (tree.diagram.model_domain _).mpr ⟨_,tree.root _ stage.zero⟩
  haveₛ⟨a,S',xa',mn,_⟩ := node.model_l Z tree.diagram models xa
  haveₛ⟨μ,lm,ln,accept,_⟩ := node.limit_l CM tree models root lim lx acc stage.zero stage.labels xa
  have loc := (row.local_iff_l Z tree.omega lm.1 ln accept inside ⟨a,mn⟩).mpr small
  have ol := (row.level_l Z).1
  have check := (stage.history.admit_iff_l CM tree models sel root lim lx acc stage.zero
    stage.labels xa' mn.1.1 (d := d) (L := L)).mpr
    ⟨fun r rx p U H rp pay => ol.transitive _ (late _ _ rx ⟨p,d,H,rp,pay⟩),repeat'⟩
  haveₛ⟨i,b,V,S,chosen,ib,mv,result⟩ := stage.stage.apply_l CM succ xa' mn loc check
  haveₛ⟨D,src⟩ := itp_node_l k tree.diagram.model_function ib mv P
  refine ⟨i,b,V,S,D,chosen,ib,mv,src,?_⟩
  haveₛ⟨_,_,_,_,⟨_,_,_,_,_,idx,_⟩,_⟩ := id row
  haveₛ⟨map,_⟩ := idx.recover_l Z tree.omega
  haveₛ⟨_,_,_,_,crit,dh,hl,_⟩ := idx
  have ld := crit.limit_l Z map
  have dc := ZFC.dc_l I CM tree.omega
  have choice := stage.history.tests_l CM tree models sel root lim lx acc stage.zero stage.labels
    xa chosen src node ld
  rcases choice with ⟨agree,where'⟩ | ⟨r,C,η,u,U,W,extra⟩
  case inr =>
    haveₛ⟨θ,H,floor⟩ := extra.segment.floor
    haveₛ⟨G₀,R₀,raw,base,act⟩ := floor.apply_l Z tree.omega dc lm.1 ln accept inside row small
    have ia := (tree.diagram.model_domain _).mpr ⟨b,ib⟩
    haveₛ⟨V',D',j,site,_,_,co,fin⟩ := stage.labels.node_l CM tree models root ⟨β,lim.1,lx⟩ stage.zero ia
    obtain ⟨rfl,rfl⟩ := site.unique_l k src
    haveₛ⟨_,le,lv,_⟩ := src.limit_l CM tree models root lim lx acc stage.zero stage.labels ia
    have degree := floor.degree_l Z tree.omega lim.1 lx acc fin co le lv extra.segment.inner
      extra.segment.first.step extra.segment.first.fresh
    refine .inl ⟨r,C,η,u,U,W,θ,H,G₀,R₀,extra,floor,?_,raw,base,act⟩
    rcases degree with bad | ⟨_,_,_,_,_,_,_,_,_,grade⟩
    · exact .inl bad
    exact .inr (grade.evaluate_l Z tree.omega dc floor lm.1 ln accept inside row small raw)
  right
  rcases result with ⟨n,H,E,nw,sp,sub,miss⟩ |
    ⟨J,U,H,A',p,T₀,R₀,q,e,C,S₀,f,sys,built,model,fn,desc⟩ |
    ⟨γ,T',O',G',R',e,h,p,new,ext,ae,edge,ultra,xp,pay⟩
  · exact (miss (agree n H E nw sp sub)).elim
  · left
    refine ⟨J,U,H,A',p,T₀,R₀,q,e,C,S₀,f,sys,built,model,fn,desc,?_⟩
    have cut : ∃ η θ H₀, Eg_floor_d D B N d η V θ H₀ := by
      rcases where' with rfl | h
      · obtain ⟨rfl,rfl⟩ := src.unique_l k node
        haveₛ⟨_,ly,ht,_⟩ := row.level_l Z
        exact ⟨μ,(eg_full_floor_l Z tree.omega ld ol (ol.transitive _ hl _ dh) ly ht lm.1 ln
          accept inside small lm.1 ln accept inside small (fun _ _ => Iff.rfl)).2⟩
      exact h
    haveₛ⟨η,θ,H₀,floor⟩ := cut
    haveₛ⟨G₁,R₁,raw,base,act⟩ := floor.apply_l Z tree.omega dc lm.1 ln accept inside row small
    have obstacle := stage.obstruction_l CM root lim lx acc xa' mn node ib mv src chosen loc ld
      inside row small floor agree base sys built model fn desc
    refine ⟨η,θ,H₀,G₁,R₁,floor,raw,base,act.resolve_right ?_,obstacle⟩
    rintro ⟨_,_,_,action⟩
    have col := action.collapse.1
    have wf := (sys.wf_iff_l Z tree.omega base mv built raw).mpr (col.well_founded_l k)
    exact wf_no_desc_l Z tree.omega wf fn desc
  haveₛ⟨P',labels⟩ := itq_predicate_l Z γ z O' G' A
  have hist := ext.history_l Z tree new.tree stage.history za stage.labels labels succ xp (by
    intro d' L' F' used
    obtain ⟨rfl,rfl,rfl⟩ := pay.unique_l used
    exact ⟨late,N,B,Y,node,row⟩)
  exact .inr ⟨γ,T',O',G',R',P',e,h,p,⟨new,stage.zero,labels,hist⟩,ext,ae,edge,ultra,xp,pay⟩

end YesMetaZFC.SetTheory.LargeCardinal
