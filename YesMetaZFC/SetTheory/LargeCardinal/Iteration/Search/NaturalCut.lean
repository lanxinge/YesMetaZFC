import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RepeatedIndex
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Selected

/-! # 实际行的前驱判别界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {y ν : M.Domain}
variable {ω c e R S j d d' γ f P i x y b r V t h D F F' q : M.Domain}
variable {p u α χ E L T c' W G N ξ W' L' R' O : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree

/-- 前驱判别式在实际行上的语义。把位置、模型码、作用段及过渡图
逐项认回后，生成元一款恰好给出最小序数支撑。 -/
theoremₛ Itp_edge_d.reach_iff_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (sj : M.SuccessorOf j ξ) (owner : Rd_entry_d ξ b O) (code : Smem_d I b N S)
    (supp : Eg_support_d ω V h d L χ) :
    ∀ x, Itp_reach_d ω T O G R ξ x ↔ M.mem x L ∧ (Ra_number_d d N x ∨ M.mem x χ) := by
  have graph := tree.diagram
  have ja := (graph.order.bound _ _ (graph.map_bound_l Z step.map)).2
  have ox := (graph.order.ordinal.mem ja).mem sj.predecessor_mem
  haveₛ⟨_,p,succ,xp,pay⟩ := step.used
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ox sj succ
  intro x
  constructor
  · rintro ⟨q,d',L',F',xq,pay',xl,hit⟩
    obtain rfl := tree.move_function.2 _ _ _ xp xq
    obtain ⟨rfl,rfl,rfl⟩ := pay.unique_l pay'
    refine ⟨xl,?_⟩
    rcases hit with ⟨c',W',R',xc,key,num⟩ | ⟨t,u,c',W',R',f,st,pred,uc,key,uf,point⟩
    · obtain rfl := graph.model_function.2 _ _ _ owner xc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code.1.1 key
      exact .inl num
    · obtain rfl := Structure.SuccessorOf.eq Z.1 sj st
      obtain rfl := step.pred.unique_l Z graph.order pred ja
      obtain rfl := graph.map_unique_l Z step.map uf
      haveₛ⟨_,family⟩ := graph.family_l Z
      obtain rfl := Z.1.eq_of_same_members V W' fun y =>
        (step.source.domain y).trans (ep_at_read_l family uc key)
      exact .inr ((supp.read x).mpr point)
  · rintro ⟨xl,num | xc⟩
    · exact ⟨p,d,L,F,xp,pay,xl,.inl ⟨b,N,S,owner,code.1.1,num⟩⟩
    · haveₛ⟨γ,gl,gen,le⟩ := (supp.read x).mp xc
      haveₛ⟨_,sj',hit⟩ := step.reach_l Z tree gl gen le
      exact (Structure.SuccessorOf.predecessor_eq Z.1 ox sj sj').symm ▸ hit

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ It_tree_d.used_l (P : M.Domain) (xp : Rd_entry_d ξ p R) (pay : It_payload_d p d L F) :
    ∃ i j V D W E h, M.SuccessorOf j ξ ∧ Itp_edge_d k ω T O G R P i j V D W E h d L F := by
  haveₛ⟨j,ja,sj⟩ := (tree.move_domain ξ).mp ⟨p,xp⟩
  rcases tree.incoming_l CM models P ja sj with ⟨q,xq,pad,_⟩ | ⟨i,V,D,W,E,h,d',L',F',edge⟩
  · obtain rfl := tree.move_function.2 _ _ _ xp xq
    haveₛ⟨x,px⟩ := pay.nonempty_l
    exact (pad _ px).elim
  haveₛ⟨r,q,sr,rq,used⟩ := edge.used
  have ox := (tree.diagram.order.ordinal.mem ja).mem sj.predecessor_mem
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ox sj sr
  obtain rfl := tree.move_function.2 _ _ _ xp rq
  obtain ⟨rfl,rfl,rfl⟩ := pay.unique_l used
  exact ⟨i,j,V,D,W,E,h,sj,edge⟩

/-- 命中集是向下闭的。编号一款必须在所属模型内限制图。 -/
theoremₛ Itp_reach_d.lower_l (hit : Itp_reach_d ω T O G R ξ x)
    (yx : M.mem y x) : Itp_reach_d ω T O G R ξ y := by
  haveₛ⟨p,d,L,F,xp,pay,xl,why⟩ := hit
  haveₛ⟨i,j,V,D,W,E,h,sj,step⟩ := tree.used_l CM models O xp pay
  have ol := step.action.length
  refine ⟨p,d,L,F,xp,pay,ol.transitive _ xl _ yx,?_⟩
  rcases why with ⟨b,N,S,xb,key,sub⟩ | ⟨u,r,b,X,Q,g,su,prev,rb,tag,rg,γ,gl,gen,le⟩
  · haveₛ⟨r,_,b',_,_,_,_,_,sr,_,_,rb,m,owner,_,_,loc,_⟩ := step.owner_l Z tree models
    have ja := (tree.diagram.order.bound _ _ (tree.diagram.map_bound_l Z step.map)).2
    obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((tree.diagram.order.ordinal.mem ja).mem
      sj.predecessor_mem) sj sr
    obtain rfl := tree.diagram.model_function.2 _ _ _ xb rb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key m.1.1
    haveₛ⟨_,_,ln,_,_⟩ := loc
    haveₛ⟨f,fn,inj⟩ := sub
    haveₛ⟨_,crit,_⟩ := step.action.critical
    have yn := owner.transitive _ ln y (ol.transitive _ xl _ yx)
    have index := (Sc_index_d.of_injection_l k crit.ordinal ((co_inj0_iff_l k).mp inj)).mono_l
      ((ol.mem xl).transitive y yx)
    haveₛ⟨g,gn,num⟩ := index.restrict_l Z tree.omega owner.transitive m owner.theory
      yn owner.cardinal_mem fn
    exact .inl ⟨b,N,S,xb,key,g,gn,(co_inj0_iff_l k).mpr num⟩
  · refine .inr ⟨u,r,b,X,Q,g,su,prev,rb,tag,rg,γ,gl,gen,.inl ?_⟩
    exact le.elim (fun xg => (ol.mem gl).transitive _ xg _ yx) fun eq => eq ▸ yx

/-- 由整条判别式在给定行上直接取界。允许所得界等于行号本身。 -/
theoremₛ It_tree_d.natural_l (xp : Rd_entry_d ξ p R) (pay : It_payload_d p d L F) :
    ∃ ν, M.IsOrdinal ν ∧ M.MemberSubset ν L ∧ M.mem d ν ∧
      ∀ x, M.mem x ν ↔ Itp_reach_d ω T O G R ξ x := by
  haveₛ⟨_,j,_,_,_,_,_,sj,step⟩ := tree.used_l CM models O xp pay
  letₛ ν := ⟪x ∈ L | Itp_reach_d(ω,T,O,G,R,ξ,x)⟫ with read
  have all x : M.mem x ν ↔ Itp_reach_d ω T O G R ξ x := by
    refine (read x).trans (and_iff_right_of_imp ?_)
    rintro ⟨q,d',L',F',xq,used,xl,_⟩
    obtain rfl := tree.move_function.2 _ _ _ xp xq
    exact (pay.unique_l used).2.1.symm ▸ xl
  have sub : M.MemberSubset ν L := fun _ h => ((read _).mp h).1
  have tr : M.TransitiveSet ν := fun x xn y yx => (all y).mpr
    (((all x).mp xn).lower_l CM tree models yx)
  haveₛ⟨_,crit,_⟩ := step.action.critical
  have gen := crit.generator_l Z tree.omega step.action.src.transitive step.action.src.closed step.action.map
  haveₛ⟨r,sr,hit⟩ := step.reach_l Z tree step.action.above gen (.inr rfl)
  have ja := (tree.diagram.order.bound _ _ (tree.diagram.map_bound_l Z step.map)).2
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1
    ((tree.diagram.order.ordinal.mem ja).mem sj.predecessor_mem) sj sr
  exact ⟨ν,step.action.length.of_transitive_subset sub tr,sub,(all d).mpr hit,all⟩

end YesMetaZFC.SetTheory.LargeCardinal
