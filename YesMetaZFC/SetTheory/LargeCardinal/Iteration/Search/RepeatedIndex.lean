import YesMetaZFC.SetTheory.LargeCardinal.Extender.SourceSubsets
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Fork
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CompatibleFork
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CompatibleCardinal

/-! # 旧行号在分叉的两处供体和共同前驱中的大小

用实际操作列确定先后次序和所属模型。保留的旧基数先在较晚供体中给出
一个后继层，再经两次有限幂子集一致性把整层送到共同前驱和较早供体。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d γ g P i x a b r δ A V n h D F : M.Domain}
variable {F' p u v α β χ E E' L Q T c' U W G N ξ ζ W' b' S₀ N₀ : M.Domain}
variable {h' L' p' O K : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

/-- 由后继所在的位置读取所属模型；树前驱由树序唯一性认回。
在共同临界点上重新取字母表，保留两处有限幂的全部子集。 -/
theoremₛ Itp_edge_d.owner_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F) :
    ∃ ξ p b N S K K₁ Q, M.SuccessorOf j ξ ∧ Rd_entry_d ξ p R ∧ It_payload_d p d L F ∧
      Rd_entry_d ξ b O ∧ Smem_d I b N S ∧ Ep_source_d I ω d K N S ∧
      Ep_source_d I ω d K₁ V Q ∧ Ea_agree_d ω d N V ∧ It_local_d I ω N S d L F ∧
      ∃ U, Ep_successor_d Z ω d L V Q F W U := by
  have graph := tree.diagram
  have ja := (graph.order.bound _ _ (graph.map_bound_l Z step.map)).2
  haveₛ⟨ξ,p,succ,xp,payload⟩ := step.used
  haveₛ⟨u,b,c',e,g,p',pred,xb,uc,je,_,xp',move⟩ := tree.steps ξ j ja succ
  obtain rfl := step.pred.unique_l Z graph.order pred ja
  obtain rfl := tree.move_function.2 _ _ _ xp xp'
  have active := move.resolve_left (by
    rintro ⟨pad,_⟩
    haveₛ⟨r,key,_⟩ := payload
    haveₛ⟨v,vp,_⟩ := (kpair_union_l M key d).mpr (.inl rfl)
    exact pad _ vp)
  haveₛ⟨N,S,_,mn,owner⟩ := (tree.sources _ _ xb).mem_l Z (models _ _ xb)
  haveₛ⟨X,Q,_,mx,parent⟩ := (tree.sources _ _ uc).mem_l Z (models _ _ uc)
  haveₛ⟨_,family⟩ := graph.family_l Z
  obtain rfl := Z.1.eq_of_same_members V X fun x =>
    (step.source.domain x).trans (ep_at_read_l family uc mx.1.1)
  haveₛ⟨Y,U,my,ty⟩ := models _ _ je
  obtain rfl := Z.1.eq_of_same_members W Y fun x =>
    (step.target.domain x).trans (ep_at_read_l family je my.1.1)
  haveₛ⟨loc,agree,ultra⟩ := active.read_l Z owner parent mn mx my ty payload
  haveₛ⟨_,crit,_⟩ := step.action.critical
  have dn := loc.elim fun _ h => h.elim fun v _ => v
  haveₛ⟨K,own⟩ := owner.rebase_l dn
    (tree.omega.subset_limitOrdinal k (crit.limit_l Z step.action.map))
    (sc_ordinal_small_l Z tree.omega owner.transitive mn owner.theory dn crit.ordinal)
  haveₛ⟨K₁,src⟩ := agree.subset_l.alphabet_l Z own parent crit.ordinal
  haveₛ⟨_,_,_,_,J,O',H,A,q,T',S',f,b',C,R',_,e',code,dst,sys,limit,model,wc,bij,emb,_⟩ := ultra
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx.1 code.1
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I my.1 dst.1
  exact ⟨ξ,p,b,N,S,K,K₁,Q,succ,xp,payload,xb,mn,own,src,agree,loc,
    U,J,O',H,A,q,T',S',f,b',C,R',e,e',sys,limit,model,my,ty,wc,bij,emb⟩

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

/-- 按操作时间排序。只在后供体检验可接受性和旧行号的基数性。
若行长不减且旧生成支撑严格低于旧行号，两处供体和共同前驱都能把
旧行号以下的每个序数编号到 d，而且旧支撑恰为 d+1。 -/
theoremₛ Itp_repeat_d.index_l (pair : Itp_repeat_d k ω T O G R P) :
    ∃ i j u ξ ζ p p' b b' V D W E h d L F W' E' h' L' F' χ δ N₀ S₀ N S,
      M.mem ξ ζ ∧ M.SuccessorOf j ξ ∧ M.SuccessorOf u ζ ∧
      Rd_entry_d ξ p R ∧ It_payload_d p d L F ∧ Rd_entry_d ζ p' R ∧ It_payload_d p' d L' F' ∧
      M.mem L' N ∧ Rd_entry_d ξ b O ∧ Smem_d I b N₀ S₀ ∧ Rd_entry_d ζ b' O ∧ Smem_d I b' N S ∧
      Itp_edge_d k ω T O G R P i j V D W E h d L F ∧ Itp_edge_d k ω T O G R P i u V D W' E' h' d L' F' ∧
      Eg_support_d ω V h d L χ ∧ Eg_support_d ω V h' d L' δ ∧ Eg_compatible_d ω V χ δ F F' ∧
      ∀ A β, M.IsOrdinal β → InnerModel.Ja_value_d A β N → Ra_acceptable_d k A β →
        Ra_card_d L N → M.MemberSubset L L' → M.mem χ L →
          M.SuccessorOf χ d ∧ Ra_local_size_d d L N₀ ∧ Ra_local_size_d d L V ∧ Ra_local_size_d d L N := by
  haveₛ⟨i,j,u,V,D,W,E,h,d,L,F,W',E',h',L',F',χ,δ,_,_,_,_,ju,e,e',a,b,both⟩ := pair
  haveₛ⟨ξ,p,c₀,N₀,S₀,_,_,_,sj,xp,pay,xc,m₀,old,_,first,_⟩ := e.owner_l Z tree models
  haveₛ⟨ζ,p',c₁,N,S,_,_,_,su,zp,pay',zc,m,owner,parent,second,loc,_⟩ := e'.owner_l Z tree models
  have ua := (tree.diagram.order.bound _ _ (tree.diagram.map_bound_l Z e'.map)).2
  have oz := (tree.diagram.order.ordinal.mem ua).mem su.predecessor_mem
  have xz : M.mem ξ ζ := by
    rcases (su j).mp ju with jz | eq
    · exact oz.transitive _ jz _ sj.predecessor_mem
    · exact Z.1.eq_of_same_members _ _ eq ▸ sj.predecessor_mem
  haveₛ⟨_,_,ln',fn,_⟩ := loc
  refine ⟨i,j,u,ξ,ζ,p,p',c₀,c₁,V,D,W,E,h,d,L,F,W',E',h',L',F',χ,δ,N₀,S₀,N,S,xz,sj,su,
    xp,pay,zp,pay',ln',xc,m₀,zc,m,e,e',a.support,b.support,both,?_⟩
  intro A β ob ln acc card sub bound
  haveₛ⟨U,low,common,small,no⟩ := both.gap_l Z owner parent e.action e'.action
    a.support b.support second fn bound (fun _ h => h) sub ob ln acc card
  have cross : Ea_agree_d ω d N N₀ :=
    fun n T x nw sp xt => (second n T x nw sp xt).trans (first n T x nw sp xt).symm
  have early := cross.low_level_l Z owner old low
  have sizes {X} (inc : M.MemberSubset U X) : Ra_local_size_d d L X :=
    fun r rl => (small r rl).imp fun _ h => ⟨inc _ h.1,h.2⟩
  refine ⟨?_,sizes early.sub,sizes common.sub,sizes low.sub⟩
  intro x
  constructor
  · intro xc
    haveₛ⟨γ,gl,gen,le⟩ := (a.support.read x).mp xc
    have dc := a.support.critical
    have od := a.support.ordinal.mem dc
    rcases KP.ordinal_trichotomy_l k od (a.support.ordinal.mem xc) with rfl | dx | xd
    · exact .inr (fun _ => Iff.rfl)
    · exact ((no γ (le.elim (fun xg => (e.action.length.mem gl).transitive _ xg _ dx)
        (fun eq => eq ▸ dx)) gl).1 gen).elim
    · exact .inl xd
  · exact fun hx => hx.elim (a.support.ordinal.transitive _ a.support.critical x)
      fun eq => (Z.1.eq_of_same_members _ _ eq).symm ▸ a.support.critical

end

end YesMetaZFC.SetTheory.LargeCardinal
