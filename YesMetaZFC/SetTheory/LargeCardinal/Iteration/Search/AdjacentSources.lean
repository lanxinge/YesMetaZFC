import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.TestSource
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CofinalCone

/-! # 相邻作用的低测试在供体上双向一致
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R S j d d' P i x b r A V n z t h D D' F F' : M.Domain}
variable {p v α μ E J L Q s T c' U W G N ξ ζ T' W' L' O K K' : M.Domain}
variable {K₀ K₁ K₂ S₁ S₂ : M.Domain}

variable {a₀ : M.Domain}

/-- 供体上的 d 测试与本次作用段相同，μ 测试与下一次作用段相同。
记录整行所属的实际站点，供读入供体的层级时使用。 -/
defₛ Itv_owner_d (k : M.Models KP) (ω O d μ V U F : M.Domain) : Prop :=
  ∃ r b N Q K K', Rd_entry_d r b O ∧ Smem_d (kp_pair_l k) b N Q ∧
    Ep_source_d (kp_pair_l k) ω d K N Q ∧ Ep_source_d (kp_pair_l k) ω μ K' N Q ∧
    Ea_agree_d ω d N V ∧ Ea_agree_d ω μ N U ∧ Ra_card_d μ U ∧ M.mem F N

/-- 交错边的三处模型。V 为作用段，W 为其超幂，U 为另一枝下一次的作用段。
在 d' 的有限幂上，两个模型拥有相同的测试；另保留实际作用图的一级反射。 -/
defₛ Itv_adjacent_d (k : M.Models KP) (ω O A d d' V U h : M.Domain) : Prop :=
  ∃ W L F K S K₁ S₁ K₂ S₂, M.mem d d' ∧ M.mem d' L ∧
    Eg_edge_d k ω V W h d L F ∧ Itv_agrees_d ω A V h d' ∧
    Ep_source_d (kp_pair_l k) ω d K V S ∧ Ep_source_d (kp_pair_l k) ω d' K₁ W S₁ ∧
    Ep_source_d (kp_pair_l k) ω d' K₂ U S₂ ∧ Ea_agree_d ω d' W U ∧
    (∃ z, Spred_s1_emb_d (kp_pair_l k) V z W z h) ∧ Itv_owner_d k ω O d d' V U F

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered

theoremₛ Itv_link_d.sources_l (link : Itv_link_d k ω T O G R P A d d') :
    ∃ V U h, Itv_station_d ω T O G R d V ∧ Itv_station_d ω T O G R d' U ∧
      Itv_adjacent_d k ω O A d d' V U h := by
  haveₛ⟨i,j,ξ,p,V,D,W,E,h,L,F,sj,xp,pay,step,dd,dl,⟨t,v,ζ,L',F',tj,jv,next⟩,part⟩ := link
  have graph := tree.diagram
  have order := graph.order
  have use : Itp_use_d T R j i ξ d L F := ⟨sj,step.pred,p,xp,pay⟩
  have early := use.origin_l CM tree models sel
  have first := next.origin_l CM tree models sel
  have ja := use.index_l Z tree
  haveₛ⟨c',_,ic,mv,_⟩ := step.source.model_l Z graph models (early.1.index_l Z tree)
  haveₛ⟨e,S₁,je,mw,tw⟩ := step.target.model_l Z graph models ja
  haveₛ⟨U,D',_,_,_,step'⟩ := next.edge_l CM tree models P
  haveₛ⟨b,T',tb,mu,_⟩ := step'.source.model_l Z graph models (first.1.index_l Z tree)
  haveₛ⟨s,_,a₀,N,Q,K₀,K,S,ss,_,_,sc,m₀,own,source,agr,loc,_,suc⟩ := step.owner_l Z tree models
  haveₛ⟨W',S',_,mw',after⟩ := (tree.sources _ _ je).mem_l Z ⟨W,S₁,mw,tw⟩
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mw.1 mw'.1
  have od := step.action.length.mem dl
  have dw := step.action.hull.low _ dl
  have below : M.MemberSubset ω d' := fun x xw => od.transitive _ dd _ (source.below x xw)
  haveₛ⟨K₁,mid⟩ := after.rebase_l dw below
    (sc_ordinal_small_l Z tree.omega tw mw after.theory dw od)
  -- 第一次后继的测试向前回收至 t。反过来，t 的测试也属于第二次的供体 r，
  -- 而 t < j ≤ r，故能从 r 回收到 j。
  haveₛ⟨r,_,_,_,_,_,K₂,S₂,sr,_,_,rb,mn,_,second,tests,_⟩ := step'.owner_l Z tree models
  have ra := order.ordinal.transitive _ (next.index_l Z tree) _ sr.predecessor_mem
  have le := ((sr j).mp jv).symm.imp_left fun eq => (Z.1.eq_of_same_members _ _ eq).symm
  haveₛ⟨_,family⟩ := graph.family_l Z
  have both : Ea_agree_d ω d' W U := by
    intro n Q x nw sp sub
    have ar : Eg_arity_d d' n x := fun _ h => (sp _).mp (sub _ h)
    constructor
    · intro xw
      exact (step'.source.domain _).mpr (first.1.return_l CM tree models sel ordered
        (.inl rfl) (.inr tj) ja ((step.target.domain _).mp xw) nw ar)
    intro xu
    have xn := (tests n Q x nw sp sub).mpr xu
    exact (step.target.domain _).mpr (first.1.return_l CM tree models sel ordered
      (.inr tj) le ra ((ep_at_read_l family rb mn.1.1).mpr xn) nw ar)
  -- 供体 s 恰为 j 的序数前驱，所以 t ≤ s。后一方向经实际超幂 W 返回。
  have sa := order.ordinal.transitive _ ja _ ss.predecessor_mem
  have ts := ((ss t).mp tj).symm.imp_left fun eq => (Z.1.eq_of_same_members _ _ eq).symm
  have old := (loc.subsets_l CM source own agr suc).mono_l Z (step.action.length.transitive _ dl)
  have test : Ea_agree_d ω d' N U := by
    intro n D x nw sp sub
    constructor
    · intro xn
      exact (step'.source.domain _).mpr (first.1.return_l CM tree models sel ordered
        (.inl rfl) ts sa ((ep_at_read_l family sc m₀.1.1).mpr xn) nw fun _ h => (sp _).mp (sub _ h))
    exact fun xu => old _ _ _ nw sp sub ((both _ _ _ nw sp sub).mpr xu)
  haveₛ⟨_,_,ln,fn,_⟩ := loc
  have dn := own.transitive _ ln _ dl
  haveₛ⟨J,large⟩ := own.rebase_l dn below
    (sc_ordinal_small_l Z tree.omega own.transitive m₀ own.theory dn od)
  haveₛ⟨_,crit,_⟩ := step'.action.critical
  have owner : Itv_owner_d k ω O d d' V U F := ⟨s,a₀,N,Q,K₀,J,sc,m₀,own,large,agr,test,
    crit.card_l Z step'.action.map (fun _ h => h) crit.source,fn⟩
  haveₛ⟨z,empty,_⟩ := tree.omega.1.1
  have arrow := graph.elementary _ _ _ _ _ _ _ _ _ step.map ic je mv.1 mw.1
  exact ⟨V,U,h,⟨i,c',_,early,ic,mv.1.1⟩,⟨t,b,T',first,tb,mu.1.1⟩,
    W,L,F,K,S,K₁,S₁,K₂,S₂,dd,dl,step.action,part,source,mid,second,both,
    ⟨z,spred_s1_of_emb_l I Z tree.omega
      ⟨c',_,e,S₁,mv.empty_pred_l I empty,mw.empty_pred_l I empty,arrow⟩⟩,owner⟩

end YesMetaZFC.SetTheory.LargeCardinal
