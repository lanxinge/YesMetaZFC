import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonTrace
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateChange

/-! # 固定低层上反复出现的谓词分歧
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d P i x a r δ A V z t h H D F u v : M.Domain}
variable {w α β μ E B B' L Q s T U G ξ θ K O C : M.Domain}

variable (k₀ : M.Models KP) in
/-- 固定同一个内部后继层和其中的一个点。任意晚的时间段中都有一条
跨越枝上节点的作用边，在其长度以下，供体和后继对该点的判定相反。 -/
set_predicate Itv_split_d / itv_split_m (α T O R P B C θ H x) in M using k₀,k₀.1 :=
  ⟪x ∈ H ∧ ∀ t ∈ α, ∃ i ∈ B, t ∈ i ∧ ∃ ξ ∈ α, ∃ j ∈ α, ∃ u ∈ i, ∃ d L F,
    (Formula.satisfies_extensionalEq_iff_eq(i,ξ) ∨ i ∈ ξ) ∧ Itp_use_d(T,R,j,u,ξ,d,L,F) ∧ θ ∈ L ∧
    ∃ D ∈ C, ∃ E ∈ C, Itv_slice_d(O,P,ξ,θ,H,D) ∧ Itv_slice_d(O,P,j,θ,H,E) ∧ x ∉ D ∧ x ∈ E⟫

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
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (diff : B ≠ B')
    (all : Itp_delta_d R δ)
include branch other diff all
local_alias "K" => ZF.models_kpi_l Z
variable (ord : M.IsOrdinal δ) (cof : Itv_unbounded_d ω T O G R δ)
    (common : Itv_common_d ω T O G R δ C)
include ord cof common

theoremₛ Itv_conflict_d.split_l (xc : M.mem x C) (conflict : Itv_conflict_d α P B x) :
    ∃ d θ H, Ek_level_d ω C d θ H ∧ Itv_split_d α T O R P B C θ H x := by
  haveₛ⟨d,V,sv,small⟩ := (common _).mp xc
  haveₛ⟨θ,H,level,_,_,eq⟩ := sv.successor_l CM tree models root lim lx acc ord cof common
  have xh := (eq _).mpr small
  have td := (common.height_l CM tree models root lim lx acc ord cof _).mpr
    ⟨level.card.1,level.limit.1⟩
  haveₛ⟨μ,U,tm,sm⟩ := cof _ td
  haveₛ⟨r,_,_,hit,_⟩ := sm.2.1
  haveₛ⟨s,_,_,first,_⟩ := sv.2.1
  have order := tree.diagram.order
  have ra := hit.1.index_l Z tree
  have dm := sm.2.2.2.1.2.1.transitive _ tm _ level.lt
  have trace {i} (ri : M.mem r i) (ia : M.mem i α) :=
    sv.slice_l CM tree models sel ordered root lim lx acc empty pred branch other diff all sm tm
      hit.1 ri level eq common ia
  refine ⟨d,θ,H,level,xh,?_⟩
  intro t ta
  haveₛ⟨v,⟨_,vb,tv⟩,_,_,rv⟩ := branch.front_directed_l Z order t r ta ra
  haveₛ⟨i,ib,vi,no,j,ja,ij,yes⟩ := conflict _ (branch.subset _ vb)
  have oi := order.ordinal.mem (branch.subset _ ib)
  have ri := rv.elim (fun e => e.symm ▸ vi) (fun h => oi.transitive _ vi _ h)
  have ti := tv.elim (fun e => e.symm ▸ vi) (fun h => oi.transitive _ vi _ h)
  have si := first.before_l k oi (order.ordinal.mem (first.1.index_l Z tree))
    (hit.1.lower_l CM tree models dm) ri
  haveₛ⟨ξ,ix,w,wa,u,ui,a,L,F,use,_,neg,pos,_⟩ :=
    sv.change_l CM tree models sel ordered root lim lx acc branch other diff all first small empty pred si no ja ij yes
  have ow := order.ordinal.mem wa
  have xw := use.1.predecessor_mem
  have xa := order.ordinal.transitive _ wa _ xw
  have rx := ix.elim (fun e => e ▸ ri) (fun h => (ow.mem xw).transitive _ h _ ri)
  have rw' := ow.transitive _ xw _ rx
  haveₛ⟨_,_,hist⟩ := tree.history_l CM models w
  have tl := use.cover_l CM tree models (ordered.strict_l Z tree) hist θ ((hist _).mpr
    ⟨r,rw',hit.1.lower_l CM tree models tm⟩)
  haveₛ⟨D,dc,left⟩ := trace rx xa
  haveₛ⟨E,ec,right⟩ := trace rw' wa
  refine ⟨i,ib,ti,ξ,xa,w,wa,u,ui,a,L,F,ix,use,tl,D,dc,E,ec,left,right,?_,?_⟩
  · haveₛ⟨_,_,_,_,_,_,_,_,_,read⟩ := left
    exact fun xd => neg ((read _).mp xd).2
  haveₛ⟨_,_,_,_,_,_,_,_,_,read⟩ := right
  exact (read x).mpr ⟨xh,pos⟩

end YesMetaZFC.SetTheory.LargeCardinal
