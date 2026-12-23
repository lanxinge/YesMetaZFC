import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedExtension
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.SelectionLimit

/-! # 带实际行记录的树的起始、填充与极限
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c R d P P' x A z h F p α β B L T G ξ T' G' R' O : M.Domain}
variable {O' : M.Domain}

/-- 根谓词、各节点的谓词迹和已经使用的被动记录在同一个树阶段上给出。 -/
structure Itq_tree_d (Z : M.Models ZF) (ω c z A α T O G R P : M.Domain) : Prop where
  stage : Itp_tree_d Z ω c α T O G R
  zero : ∀ x, ¬ M.mem x z
  labels : Itp_predicate_d α z O G A P
  history : Itq_history_d (ZF.modelsKP Z) ω O R P

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ itq_root_l (ready : It_source_d Z ω c) (literal : It_mem_d I c) (A : M.Domain) :
    ∃ z α T O G P, M.SuccessorOf α z ∧ Itq_tree_d Z ω c z A α T O G z P := by
  haveₛ⟨z,α,T,O,G,empty,succ,stage,_⟩ := itp_root_l Z ready literal
  haveₛ⟨P,labels⟩ := itq_predicate_l Z α z O G A
  exact ⟨z,α,T,O,G,P,succ,stage,empty,labels,Itq_history_d.empty_l k empty⟩

variable (stage : Itq_tree_d Z ω c z A α T O G R P)
include stage

/-- 给定实际的良基共尾枝，在它的直极限上重算谓词，记录表原样保留。 -/
theoremₛ Itq_tree_d.limit_l (lim : M.IsLimitOrdinal α)
    (wf : It_wf_branch_d Z ω α T O G B) :
    ∃ β T' O' G' P', It_limit_extension_d Z ω c α T O G R B β T' O' G' ∧
      Itq_tree_d Z ω c z A β T' O' G' R P' := by
  have old := stage.stage.tree
  have za := (old.diagram.model_domain _).mpr ⟨_,old.root _ stage.zero⟩
  haveₛ⟨β,T',O',G',ext,new⟩ := stage.stage.limit_l Z lim wf
  haveₛ⟨P',labels⟩ := itq_predicate_l Z β z O' G' A
  exact ⟨β,T',O',G',P',ext,new,stage.zero,labels,
    (ext.prefix_l Z).history_l Z old ext.tree stage.history za stage.labels labels
      (fun _ _ _ _ _ h _ no => (no h).elim)⟩

/-- 填充时没有实际行，不改变先前的行号和记录。 -/
theoremₛ Itq_tree_d.pad_l (succ : M.SuccessorOf α ξ) :
    ∃ β T' O' G' R' P', Itq_tree_d Z ω c z A β T' O' G' R' P' ∧
      It_extension_d α ξ ξ T O G R β T' O' G' R' ∧ ∀ p, Rd_entry_d ξ p R' → ∀ x, ¬ M.mem x p := by
  have old := stage.stage.tree
  have za := (old.diagram.model_domain _).mpr ⟨_,old.root _ stage.zero⟩
  haveₛ⟨β,T',O',G',R',new,ext,pad⟩ := stage.stage.pad_l Z succ
  haveₛ⟨P',labels⟩ := itq_predicate_l Z β z O' G' A
  haveₛ⟨p,xp⟩ := (new.tree.move_domain _).mpr ⟨_,ext.1.predecessor_mem,succ⟩
  refine ⟨β,T',O',G',R',P',⟨new,stage.zero,labels,
    ext.history_l Z old new.tree stage.history za stage.labels labels succ xp ?_⟩,ext,pad⟩
  intro d L F pay
  haveₛ⟨x,px⟩ := pay.nonempty_l
  exact (pad _ xp _ px).elim

end YesMetaZFC.SetTheory.LargeCardinal
