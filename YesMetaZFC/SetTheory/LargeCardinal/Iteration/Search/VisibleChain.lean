import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.NextCritical
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchSupremum

/-! # 两条枝共有的参数在整条交错临界点列上逐段相符
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R j d d' f f' g P i x a r δ A n z t h F : M.Domain}
variable {F' q u v α B B' L s T G ξ ζ Y' ν L' q' O : M.Domain}

variable {m X J J' H H' X₀ X₁ Q Q₀ Q₁ P' β : M.Domain}
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
section
variable (branch : It_branch_d α T B) (other : It_branch_d α T B')
    (left : Itv_branch_d T O G B Y q f) (right : Itv_branch_d T O G B' Y' q' f')
    (ordered : Itp_length_order_d O R) (all : Itp_history_d ω T O G R α δ)
include branch other left right ordered all

omit all in
/-- 给定同一个可见的 A。根据当前边所在的枝读取它的代表，
另一枝只用于确定截面右端。 -/
theoremₛ Itp_critical_d.link_l (P : M.Domain) (seq : Itp_alternating_d ω α B B' h)
    (crit : Itp_critical_d ω δ T R h g)
    (one : Itv_ready_d B T q f A r) (two : Itv_ready_d B' T q' f' A r)
    (ni : Rd_entry_d n i h) (ri : M.mem r i) (nm : M.SuccessorOf m n)
    (nd : Rd_entry_d n d g) (md : Rd_entry_d m d' g) :
    Itv_link_d k ω T O G R P A d d' := by
  haveₛ⟨_,_,j,u,ξ,L,F,nm',mj,first⟩ := (crit.read _ _).mp nd
  haveₛ⟨_,s,v,t,ζ,L',F',ms,sv,second⟩ := (crit.read _ _).mp md
  obtain rfl := Structure.SuccessorOf.eq Z.1 nm nm'
  have ij := seq.step nm ni mj
  have jv := seq.step ms mj sv
  have lt := (crit.steps_l CM tree models sel branch other seq ni nm nd md).1
  have order := tree.diagram.order
  have ja := first.index_l Z tree
  have rj := (order.ordinal.mem ja).transitive _ ij.lt_l _ ri
  haveₛ⟨ν,on,hist⟩ := tree.history_l CM models j
  obtain ⟨tj,dn⟩ := jv.hit_l Z tree sel branch other (seq.lone mj) second hist
  rcases ij with ⟨_,next⟩ | ⟨_,next⟩
  · exact first.section_l CM tree models sel ordered P other right two next.1 rj hist on lt dn tj jv.lt_l second
  · exact first.section_l CM tree models sel ordered P branch left one next.1 rj hist on lt dn tj jv.lt_l second

/-- 先等两边都已有 A 的名字，再取交错边。整列只在背景模型中构造。 -/
theoremₛ Itv_branch_d.chain_l (P : M.Domain) (ne : B ≠ B')
    (common : (∀ x, ¬ M.mem x A) ∨ M.mem A Y ∧ M.mem A Y') :
    ∃ g, M.IsCofinalOrdinalSequence I g ω δ ∧
      ∀ ⦃n m d d'⦄, M.SuccessorOf m n → Rd_entry_d n d g → Rd_entry_d m d' g →
        Itv_link_d k ω T O G R P A d d' := by
  have order := tree.diagram.order
  have startAt : ∃ r, M.mem r α ∧ Itv_ready_d B T q f A r ∧ Itv_ready_d B' T q' f' A r := by
    rcases common with empty | ⟨ay,ay'⟩
    · haveₛ⟨z,zero,_⟩ := tree.omega.1.1
      exact ⟨z,(tree.diagram.model_domain _).mpr ⟨c,tree.root z zero⟩,
        fun {_ _} _ _ _ => .inl empty,fun {_ _} _ _ _ => .inl empty⟩
    haveₛ⟨u,ua,ready⟩ := left.ready_l Z tree.diagram branch ay
    haveₛ⟨v,va,ready'⟩ := right.ready_l Z tree.diagram other ay'
    haveₛ⟨r,⟨_,rb,ur⟩,_,_,vr⟩ := branch.front_directed_l Z order u v ua va
    exact ⟨r,branch.subset _ rb,ready.later_l order branch ur,ready'.later_l order other vr⟩
  haveₛ⟨r,ra,one,two⟩ := startAt
  haveₛ⟨h,x,_,seq,cf,_,rx,_,_,start⟩ := branch.alternate_l Z order other tree.omega ne ra
  haveₛ⟨g,crit⟩ := seq.critical_l CM tree models branch other all
  refine ⟨g,crit.cofinal_l CM tree models sel branch other seq all,?_⟩
  intro n m d d' nm nd md
  have nw := (crit.graph.bound_l nd).1
  haveₛ⟨i,ia,ni⟩ := seq.graph.2.1 _ nw
  apply crit.link_l CM tree models sel branch other left right ordered P seq one two ni _ nm nd md
  haveₛ⟨z,empty,zw⟩ := tree.omega.1.1
  have zx := start z empty
  rcases (tree.omega.isOrdinal k).compare_eq_l Z.1 zw nw with eq | zn | nz
  · subst n
    exact (fn0_function_l k seq.graph).1.2 _ _ _ zx ni ▸ rx
  · exact (order.ordinal.mem ia).transitive _ (cf.2.1.2 _ zw _ nw zn _ _ zx ni) _ rx
  · exact (empty _ nz).elim

end

variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc

/-- 两个候选解的公共初段无需穷尽任一商。对其中任意一个共同参数，
临界点可以重新选取，但一经选定，所有截面由同一列给出。 -/
theoremₛ Itb_match_d.reflect_l
    (one : Itb_match_d α T J O G X₀ Y P Q₀ L H B)
    (two : Itb_match_d α T J' O G X₁ Y' P' Q₁ L' H' B') (ne : B ≠ B') :
    Itp_length_fault_d O R ∨ Itp_length_order_d O R ∧ ∃ δ, Itp_delta_d R δ ∧ M.IsCofinality I ω δ ∧
      ∀ A, ((∀ x, ¬ M.mem x A) ∨ M.mem A Y ∧ M.mem A Y') →
      ∃ g, M.IsCofinalOrdinalSequence I g ω δ ∧
      ∀ ⦃n m d d'⦄, M.SuccessorOf m n → Rd_entry_d n d g → Rd_entry_d m d' g →
        Itv_link_d k ω T O G R P A d d' := by
  rcases tree.length_order_l CM models with bad | good
  · exact .inl bad
  have first := one.1
  have second := two.1
  haveₛ⟨i,_,_,fork⟩ := first.fork_l k tree.diagram.order second ne
  haveₛ⟨h,g,_,δ,seq,_,_,_,_,bounds,_,_,cf,_⟩ := first.critical_sequence_l CM tree models
    root lim lx acc second sel ne (first.subset _ fork.left)
  have exactδ := bounds.supremum_l CM tree models root lim lx acc first second seq good
  have diag := tree.diagram.atomic_l Z tree.omega
  haveₛ⟨q,f,view⟩ := one.visible_l Z diag
  haveₛ⟨q',f',view'⟩ := two.visible_l Z diag
  exact .inr ⟨good,δ,exactδ,cf,fun _ h =>
    view.chain_l CM tree models sel first second view' good bounds P ne h⟩

end YesMetaZFC.SetTheory.LargeCardinal
