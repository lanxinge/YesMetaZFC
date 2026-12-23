import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedPredicate

/-! # 延伸树时逐行保持供体记录
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d P P' i r A z h F q p α β B L T U G : M.Domain}
variable {N ξ T' G' R' O O' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (next : It_tree_d Z ω c β T' O' G' R')
    (old : Itq_history_d k ω O R P)
    (za : M.mem z α) (pred : Itp_predicate_d α z O G A P)
    (target : Itp_predicate_d β z O' G' A P')
include tree next old za pred target

/-- 在旧树最后的位置至多增加一条有效操作。对每一条活动行，
只在加入时检查它的供体和更早的行长。极限和填充不增添这种操作。 -/
theoremₛ Itp_prefix_d.history_l (keep : Itp_prefix_d α T O G R T' O' G' R')
    (add : ∀ ξ p d L F, Rd_entry_d ξ p R' → It_payload_d p d L F → ¬ Rd_entry_d ξ p R →
      M.mem ξ α ∧ (∀ r U, M.mem r ξ → Itp_length_d R r U → M.mem U L) ∧
        ∃ N B X, Itp_node_d O P ξ N B ∧ Eg_record_d k ω B L d F X) :
    Itq_history_d k ω O' R' P' := by
  have earlier {ξ p} (xp : Rd_entry_d ξ p R) : M.mem ξ α := by
    haveₛ⟨j,ja,sj⟩ := (tree.move_domain ξ).mp ⟨p,xp⟩
    exact tree.diagram.order.ordinal.transitive _ ja _ sj.predecessor_mem
  have past {ξ r U} (xa : M.mem ξ α) (rx : M.mem r ξ) (h : Itp_length_d R' r U) :
      Itp_length_d R r U := by
    haveₛ⟨p,d,F,rp,pay⟩ := h
    exact ⟨p,d,F,(keep.earlier_move_l Z tree next xa rx _).mp rp,pay⟩
  constructor
  · rintro ⟨r,ξ,U,L,rx,h,⟨p,d,F,xp,pay⟩,no⟩
    by_cases before : Rd_entry_d ξ p R
    · exact old.strict ⟨r,ξ,U,L,rx,past (earlier before) rx h,⟨p,d,F,before,pay⟩,no⟩
    haveₛ⟨xa,above,_⟩ := add _ _ _ _ _ xp pay before
    exact no (above _ _ rx (past xa rx h))
  intro ξ p d L F xp pay
  have existsRow : M.mem ξ α ∧ ∃ N B X, Itp_node_d O P ξ N B ∧ Eg_record_d k ω B L d F X := by
    by_cases before : Rd_entry_d ξ p R
    · exact ⟨earlier before,old.read before pay⟩
    haveₛ⟨xa,_,read⟩ := add _ _ _ _ _ xp pay before
    exact ⟨xa,read⟩
  haveₛ⟨xa,N,B,X,node,row⟩ := existsRow
  exact ⟨N,B,X,keep.node_l Z tree next za pred target xa node,row⟩

theoremₛ It_extension_d.history_l (ext : It_extension_d α ξ i T O G R β T' O' G' R')
    (succ : M.SuccessorOf α ξ) (xp : Rd_entry_d ξ p R')
    (read : ∀ d L F, It_payload_d p d L F →
      (∀ r U, M.mem r ξ → Itp_length_d R r U → M.mem U L) ∧
        ∃ N B X, Itp_node_d O P ξ N B ∧ Eg_record_d k ω B L d F X) :
    Itq_history_d k ω O' R' P' := by
  apply (ext.prefix_l Z).history_l Z tree next old za pred target
  intro r q d L F rq pay new
  have eq : r = ξ := Classical.byContradiction fun no => new ((ext.2.2.2.2.2 r q no).mp rq)
  subst r
  obtain rfl := next.move_function.2 _ _ _ xp rq
  exact ⟨succ.predecessor_mem,read _ _ _ pay⟩

end YesMetaZFC.SetTheory.LargeCardinal
