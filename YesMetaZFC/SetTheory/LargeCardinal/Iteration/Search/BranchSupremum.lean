import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.LengthOrder
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CriticalSequence

/-! # 由两枝的交替临界点列算出整棵树的行号上确界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d f g i x r δ A n z h F p α β B B' : M.Domain}
variable {L Q s T U W G ξ ζ O : M.Domain}

/-- 树的活动行长度的上确界。 -/
set_predicate Itp_delta_d / itp_delta_m (R δ) in M :=
  ⟪∀ x, x ∈ δ ↔ ∃ ξ L, Itp_length_d(R,ξ,L) ∧ x ∈ L⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (branch : It_branch_d α T B) (other : It_branch_d α T B')
    (seq : Itp_alternating_d ω α B B' f)
include tree branch other seq

/-- 交替序列每次越界的后继均为活动步，故操作列中的活动位置共尾。 -/
theoremₛ Itp_alternating_d.later_l (ra : M.mem r α) :
    ∃ ξ L, M.mem ξ α ∧ M.mem r ξ ∧ Itp_length_d R ξ L := by
  have order := tree.diagram.order
  haveₛ⟨n,i,ni,ri⟩ := seq.cofinal_l Z tree.omega order branch other ra
  haveₛ⟨s,ns,sw⟩ := tree.omega.1.2 _ (seq.graph.bound_l ni).1
  haveₛ⟨j,ja,sj⟩ := seq.graph.2.1 _ sw
  have turn := seq.step ns ni sj
  haveₛ⟨_,ξ,d,L,F,⟨succ,_,p,xp,pay⟩,_⟩ := turn.active_l Z tree branch other (seq.lone ni)
  have xa := order.ordinal.transitive _ ja _ succ.predecessor_mem
  refine ⟨ξ,L,xa,?_,p,d,F,xp,pay⟩
  rcases (succ i).mp turn.lt_l with ix | eq
  · exact (order.ordinal.mem xa).transitive _ ix _ ri
  · exact Z.1.eq_of_same_members _ _ eq ▸ ri

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (branch : It_branch_d α T B) (other : It_branch_d α T B')
include branch other

theoremₛ Itp_history_d.supremum_l (seq : Itp_alternating_d ω α B B' f) (all : Itp_history_d ω T O G R α δ)
    (ordered : Itp_length_order_d O R) : Itp_delta_d R δ := by
  intro x
  refine (all x).trans ⟨?_,?_⟩
  · rintro ⟨r,_,p,d,L,F,rp,pay,xl,_⟩
    exact ⟨r,L,⟨p,d,F,rp,pay⟩,xl⟩
  rintro ⟨ξ,L,one,xl⟩
  have xa : M.mem ξ α := by
    haveₛ⟨p,_,_,xp,_⟩ := one
    haveₛ⟨_,ja,sj⟩ := (tree.move_domain _).mp ⟨p,xp⟩
    exact tree.diagram.order.ordinal.transitive _ ja _ sj.predecessor_mem
  haveₛ⟨ζ,U,za,xz,two⟩ := seq.later_l Z tree branch other xa
  haveₛ⟨r,W,ra,zr,three⟩ := seq.later_l Z tree branch other za
  exact ⟨r,ra,ordered.two_l CM tree models root lim lx acc xz zr one two three x xl⟩

/-- 两条不同共尾枝给出节点序列和临界点序列。只要旧行号严格递增并在以后
的供体中仍为基数，临界点的上确界就是树的行长上确界。否则指出具体出错的两行。 -/
theoremₛ It_branch_d.critical_sequence_l (sel : Itp_selected_parent_d ω α T O G R)
    (ne : B ≠ B') (ra : M.mem r α) :
    ∃ f g i δ, Itp_alternating_d ω α B B' f ∧ M.mem i B ∧ M.mem r i ∧
      (∀ z, (∀ x, ¬ M.mem x z) → Rd_entry_d z i f) ∧ M.IsCofinalOrdinalSequence I f ω α ∧
      Itp_history_d ω T O G R α δ ∧ Itp_critical_d ω δ T R f g ∧
      M.IsCofinalOrdinalSequence I g ω δ ∧ M.IsCofinality I ω δ ∧
      (Itp_length_fault_d O R ∨ Itp_delta_d R δ) := by
  haveₛ⟨f,i,_,seq,cf,ib,ri,_,_,start⟩ := branch.alternate_l Z tree.diagram.order other tree.omega ne ra
  haveₛ⟨δ,_,all⟩ := tree.history_l CM models α
  haveₛ⟨g,graph⟩ := seq.critical_l CM tree models branch other all
  have cg := graph.cofinal_l CM tree models sel branch other seq all
  exact ⟨f,g,i,δ,seq,ib,ri,start,cf,all,graph,cg,
    (ZF.cf_omega_iff_l I Z tree.omega).mpr ⟨g,cg⟩,(tree.length_order_l CM models).imp_right
      fun h => all.supremum_l CM tree models root lim lx acc branch other seq h⟩

end YesMetaZFC.SetTheory.LargeCardinal
