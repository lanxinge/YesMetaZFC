import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.StableLabels
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateConflict

/-! # 共同坐标首次翻转必出自跨越的活动步
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d P i x b r δ A V z h D F p u v : M.Domain}
variable {α β μ B B' L Q T c' U W G ξ Q' O : M.Domain}

/-- 行 ξ 的供体和新站在同一个 d 小的对象上给出相反标签。
作用段早于给定的枝上节点 i，行号至少为 i。 -/
set_predicate Itv_change_d / itv_change_m (α T O R P d x i ξ) in M using (Extensional M) :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,ξ) ∨ i ∈ ξ) ∧ ∃ j ∈ α, ∃ u ∈ i, ∃ μ L F,
    Itp_use_d(T,R,j,u,ξ,μ,L,F) ∧ d ∈ L ∧ ¬ rd_entry0_sat_l(ξ,x,P) ∧ rd_entry0_sat_l(j,x,P) ∧
    ∃ b W S c U Q, rd_entry0_sat_l(ξ,b,O) ∧ kpair0_sat_l(b,W,S) ∧
      rd_entry0_sat_l(j,c,O) ∧ kpair0_sat_l(c,U,Q) ∧ Ra_hered_d(d,W,x) ∧ Ra_hered_d(d,U,x)⟫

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
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (diff : B ≠ B')
    (all : Itp_delta_d R δ) (sv : Itv_stable_d ω T O G R δ d V)
    (first : Itv_origin_d ω T O G R d r) (small : Ra_hered_d d V x)
    (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include branch other diff all sv first small empty pred

/-- i 处为负，之后第一次正标记只能在活动后继。极限的共尾祖先或
填充步的直前驱都会提前给出正标记。活动步也必须越过 i 向前取源。 -/
theoremₛ Itv_stable_d.change_l (ri : M.mem r i) (neg : ¬ Rd_entry_d i x P)
    (ja : M.mem j α) (ij : M.mem i j) (pos : Rd_entry_d j x P) :
    ∃ ξ, Itv_change_d α T O R P d x i ξ := by
  obtainₛ D,read := ⟪u ∈ α | i ∈ u ∧ rd_entry0_sat_l(u,x,P)⟫ via₀ k
  haveₛ⟨v,vd,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨j,(read j).mpr ⟨ja,ij,pos⟩⟩
  haveₛ⟨va,iv,xv⟩ := (read v).mp vd
  have order := tree.diagram.order
  have ov := order.ordinal.mem va
  have low u (uv : M.mem u v) (iu : i = u ∨ M.mem i u) : ¬ Rd_entry_d u x P := by
    rcases iu with rfl | lt
    · exact neg
    exact fun h => min _ ((read _).mpr ⟨order.ordinal.transitive _ va _ uv,lt,h⟩) uv
  have before u (uv : M.mem u v) (edge : Rd_entry_d u v T) : M.mem u i := by
    rcases ov.compare_eq_l Z.1 iv uv with eq | lt | gt
    · subst u
      exact (neg ((sv.label_edge_l CM tree models sel ordered root lim lx acc branch other diff
        all first small empty pred ri edge).mpr xv)).elim
    · have ru := (ov.mem uv).transitive _ lt _ ri
      exact (low _ uv (.inr lt) ((sv.label_edge_l CM tree models sel ordered root lim lx acc
        branch other diff all first small empty pred ru edge).mpr xv)).elim
    exact gt
  rcases ov.classify Z.1 with zero | ⟨ξ,ox,succ⟩ | lim'
  · exact (zero _ iv).elim
  · have xv' := succ.predecessor_mem
    have ix := ((succ i).mp iv).elim (fun h => Or.inr h) (fun h => Or.inl (Z.1.eq_of_same_members _ _ h))
    have rx := ix.elim (fun eq => eq ▸ ri) fun lt => ox.transitive _ lt _ ri
    have xa := order.ordinal.transitive _ va _ xv'
    rcases tree.incoming_l CM models P va succ with ⟨_,_,_,pad,_⟩ | ⟨u,_,_,_,_,_,μ,L,F,step⟩
    · have xi := before _ xv' ((pad.2 _).mpr (.inr (order.refl _ xa)))
      exact (KP.mem_irrefl_d k ξ (ix.elim (fun eq => eq ▸ xi) fun h => ox.transitive _ h _ xi)).elim
    have pred' := step.pred
    have ua := order.ordinal.transitive _ va _ pred'.1
    have ui := before u pred'.1 ((pred'.2 _).mpr (.inr (order.refl _ ua)))
    haveₛ⟨ξ',p,succ',xp,pay⟩ := step.used
    obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ox succ succ'
    have use : Itp_use_d T R v u ξ μ L F := ⟨succ,pred',p,xp,pay⟩
    haveₛ⟨_,_,hist⟩ := tree.history_l CM models v
    have rv := ov.transitive _ iv _ ri
    have bound := use.cover_l CM tree models (ordered.strict_l Z tree) hist _ ((hist d).mpr ⟨r,rv,first.1⟩)
    haveₛ⟨b,W,S,xb,mw⟩ := tree.diagram.model_l Z xa
    haveₛ⟨c',U,Q',vc,mu⟩ := tree.diagram.model_l Z va
    have room {i b W S} (ri : M.mem r i) (bi : Rd_entry_d i b O) (tag : KPair_d M b W S) :=
      sv.persistent_l CM tree models sel ordered root lim lx acc branch other diff all first small ri bi tag
    exact ⟨ξ,ix,v,va,u,ui,μ,L,F,use,bound,low _ xv' ix,xv,b,W,S,c',U,Q',xb,mw.1,vc,mu.1,
      room rx xb mw.1,room rv vc mu.1⟩
  haveₛ⟨u,uv,edge,iu⟩ := order.cofinal _ va lim' i iv
  have ui := before _ uv edge
  exact (KP.mem_irrefl_d k u (iu.elim (fun eq => eq ▸ ui) fun h => (ov.mem uv).transitive _ h _ ui)).elim

end YesMetaZFC.SetTheory.LargeCardinal
