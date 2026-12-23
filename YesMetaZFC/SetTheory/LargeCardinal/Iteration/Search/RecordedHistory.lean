import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Local
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.IndexFailure

/-! # 由被动记录选取的递增行及其基数保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d P i x r A z h F q p α β B L Q T : M.Domain}
variable {G N ξ O : M.Domain}

/-- 树的非填充行严格递增，每一行都由当时供体的被动谓词读出。
这里不预设后续节点保留了早先基数，也不要求供体上的其他记录完备。 -/
structure Itq_history_d (l : M.Models KP) (ω O R P : M.Domain) : Prop where
  strict : ¬ Itc_reversal_d R
  read : ∀ ⦃ξ p d L F⦄, Rd_entry_d ξ p R → It_payload_d p d L F →
    ∃ N B X, Itp_node_d O P ξ N B ∧ Eg_record_d l ω B L d F X

theoremₛ Itq_history_d.empty_l (l : M.Models KP) (empty : ∀ x, ¬ M.mem x R) :
    Itq_history_d l ω O R P := by
  have no {i p} (ip : Rd_entry_d i p R) : False := ip.elim fun q h => empty q h.2
  refine ⟨fun ⟨_,_,_,_,_,⟨_,_,_,ip,_⟩,_⟩ => no ip,fun {_ _ _ _ _} ip _ => (no ip).elim⟩

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 在实际使用位置逐项排除两种局部反例。 -/
theoremₛ Itq_history_d.sound_l (hist : Itq_history_d k ω O R P) :
    ¬ Itc_fault_d k ω T O R P := by
  rintro (rev | ⟨_,_,_,_,_,_,_,_,row,no,_⟩)
  · exact hist.strict rev
  haveₛ⟨_,xp,pay⟩ := row.use.2.2
  haveₛ⟨_,_,_,node,rec⟩ := hist.read xp pay
  obtain ⟨rfl,rfl⟩ := node.unique_l k row.owner
  exact no (rec.level_l Z).2.2.2

end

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

/-- 每个节点都保留了此前全部行号的基数性，包含最后一个尚未选行的节点。 -/
theoremₛ Itq_history_d.cards_l :
    ∀ ⦃j ξ L⦄, M.mem j α → M.mem ξ j → Itp_length_d R ξ L → Itc_card_d O j L := by
  exact (tree.cards_or_fault_l CM models sel root lim lx acc empty pred).resolve_left (hist.sound_l Z)

end YesMetaZFC.SetTheory.LargeCardinal
