import YesMetaZFC.SetTheory.LargeCardinal.Extender.TestSegment
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedLayers
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.NaturalCut

/-! # 前驱和供体有限幂测试不一致的精确来源
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d γ f g P i x y a b A V n z h H : M.Domain}
variable {D F p u α β η B L Q T c' U W G N ξ Q' T' V' A' i' D₀ : M.Domain}
variable {V₀ κ θ K O C : M.Domain}

/-- 前驱用新临界点 d 压小了自己的旧行号 L。d 严格超过旧临界点 κ，
旧行只能通过生成元命中 d。同时取出前驱独有的一元测试和最大可作用段。 -/
structure Itq_extra_d (l : M.Models KP) (ω O G R P i V B N d L D C η a U W : M.Domain) : Prop where
  cause : ∃ p κ F, Rd_entry_d i p R ∧ It_payload_d p κ L F ∧ M.mem κ d ∧ M.mem d L ∧
    ¬ Ra_number_d κ V d ∧ Ra_number_d d V L ∧
    (∃ j u c W Q h, M.SuccessorOf j i ∧ Rd_entry_d u c O ∧ KPair_d M c W Q ∧
      It_map_d G u j h ∧ ∃ x, M.mem x L ∧ Eg_generator_d ω W h κ x ∧ (M.mem d x ∨ d = x)) ∧
    ∃ n T A, M.mem n ω ∧ Num_d 1 n ∧ Ep_space_d d n T ∧ M.MemberSubset A T ∧
      M.mem A V ∧ ¬ M.mem A N ∧ ∃ y, M.mem y A
  source : Itp_node_d O P i V D
  segment : Eg_segment_d l ω D V B N d L C η a U W

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
variable (hist : Itq_history_d k ω O R P)
include hist
local_alias "K" => ZF.models_kpi_l Z

/-- 两个模型的全部有限幂测试可在同一 J_L 中比较。若不一致，
差异一定来自前驱一侧，而且在非空的一元测试上已经可见。 -/
theoremₛ Itq_history_d.tests_l (xa : M.mem ξ α) (parent : Itp_parent_d ω T O G R ξ d i)
    (src : Itp_node_d O P i V D) (own : Itp_node_d O P ξ N B) (ld : M.IsLimitOrdinal d) :
    (Ea_agree_d ω d N V ∧ (i = ξ ∨ ∃ η θ H, Eg_floor_d D B N d η V θ H)) ∨
    ∃ L C η a U W, Itq_extra_d k ω O G R P i V B N d L D C η a U W := by
  rcases parent.1 with rfl | ⟨ix,p,κ,L,F,ip,pay,dl,how⟩
  · obtain ⟨rfl,rfl⟩ := src.unique_l k own
    exact .inl ⟨fun _ _ _ _ _ _ => Iff.rfl,.inl rfl⟩
  have hw := tree.omega
  have graph := tree.diagram
  have ia := graph.order.ordinal.transitive _ xa _ ix
  haveₛ⟨V₀,D₀,C,node,row⟩ := hist.read ip pay
  obtain ⟨sameV,sameD⟩ := node.unique_l k src
  subst V₀ D₀
  haveₛ⟨ol,lc,ht,valid⟩ := row.level_l Z
  have one : Itp_length_d R i L := ⟨p,κ,F,ip,pay⟩
  haveₛ⟨γ,lg,ln,good,_⟩ := own.limit_l CM tree models root lim lx acc empty pred xa
  haveₛ⟨b,S,xb,mn,_⟩ := own.model_l Z graph models xa
  have card := hist.cards_l CM tree models sel root lim lx acc empty pred xa ix one _ _ _ xb mn.1.1
  have labels := hist.persistent_l CM tree models sel root lim lx acc empty pred one
    (src.labels_l k pred) lc ix xa
  have layer := ja_value_congr_l K ol lc (B := B) fun x xc =>
    (Itc_miss_d.agree_l labels x xc).symm.trans (own.labels_l k pred x).symm
  have high := (eg_tests_iff_l Z hw ld ol dl layer ht lg.1 ln card.1 good).mpr (card.2.2 _ dl)
  haveₛ⟨η,le,lv,accept,_⟩ := src.limit_l CM tree models root lim lx acc empty pred ia
  haveₛ⟨_,j,_,_,_,_,_,sj,step⟩ := tree.used_l CM models P ip pay
  haveₛ⟨i',_,c,V',Q,_,_,_,sj',_,_,ic,mv,old,_,_,loc,_⟩ := step.owner_l Z tree models
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 (graph.order.ordinal.mem ia) sj sj'
  haveₛ⟨_,family⟩ := graph.family_l Z
  have eq := Z.1.eq_of_same_members V V' fun x =>
    (src.domain x).trans (ep_at_read_l family ic mv.1.1)
  subst V'
  have ll := loc.2.2.1
  by_cases small : Ra_number_d d V L
  · right
    have no := valid.large_l Z hw le.1 lv mv loc
    haveₛ⟨_,crit,_⟩ := step.action.critical
    have dv := old.transitive _ ll _ dl
    haveₛ⟨f,fv,inj⟩ := id small
    have kd : M.mem κ d := by
      have bad (sub : M.MemberSubset d κ) : False :=
        no ⟨f,fv,(co_inj0_iff_l k).mpr ⟨((co_inj0_iff_l k).mp inj).1.mono_target_l I sub,
          ((co_inj0_iff_l k).mp inj).2⟩⟩
      rcases KP.ordinal_trichotomy_l k crit.ordinal ld.1 with eq | h | h
      · exact (bad (eq ▸ fun _ h => h)).elim
      · exact h
      exact (bad (crit.ordinal.transitive _ h)).elim
    have num : ¬ Ra_number_d κ V d := by
      rintro ⟨g,gv,id'⟩
      haveₛ⟨h,hv,lh⟩ := ja_comp_inj_l Z le.1 lv ll dv old.cardinal_mem fv gv
        ((co_inj0_iff_l k).mp inj) ((co_inj0_iff_l k).mp id')
      exact no ⟨h,hv,(co_inj0_iff_l k).mpr lh⟩
    haveₛ⟨a,U,W,seg⟩ := eg_segment_l Z hw ld dl lc ht le.1 lv accept ll small lg.1 ln good card
      (fun x xc => (Itc_miss_d.agree_l labels x xc).symm.trans (own.labels_l k pred x).symm)
    refine ⟨L,C,η,a,U,W,⟨p,κ,F,ip,pay,kd,dl,num,small,?_,?_⟩,src,seg⟩
    · rcases how with ⟨c',V',Q',ic',key,bad⟩ | ⟨j',u,c',W,Q',h,succ,_,uc,key,map,why⟩
      · obtain rfl := graph.model_function.2 _ _ _ ic ic'
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M mv.1.1 key
        exact (num bad).elim
      exact ⟨j',u,c',W,Q',h,succ,uc,key,map,why⟩
    haveₛ⟨n,T',A',nw,num',sp,sub,av,out,ne⟩ := eg_test_escape_l Z hw ld ol dl lc ht le.1 lv ll small
    exact ⟨n,T',A',nw,num',sp,sub,av,fun an => out ((high _ _ _ nw sp sub).mpr an),ne⟩
  haveₛ⟨agree,floor⟩ := eg_full_floor_l Z hw ld ol dl lc ht le.1 lv accept ll small
    lg.1 ln good card.1 (card.2.2 _ dl)
    (fun x xc => (Itc_miss_d.agree_l labels x xc).symm.trans (own.labels_l k pred x).symm)
  exact .inl ⟨agree,.inr ⟨η,floor⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
