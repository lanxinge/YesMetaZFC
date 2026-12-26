import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RecordedHistory
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyIdentity
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RecordedLimit

/-! # 记录树与不可达支撑历史的界限 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S d P i a A t H D F p α β B J L : M.Domain}
variable {Q T G π θ O z : M.Domain}
variable {A' G' K' O' T' : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (stage : Itq_tree_d Z ω c z A α T O G R P)
    (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include CM stage root lim lx acc

/-- 同一张有非填充步的记录树明确区分两种复制。
它不可能有覆盖全长的不可达支撑历史，却有逐站复制表，
而且任一良基枝都可在这张表上取两份根谓词的极限。 -/
theoremₛ Itq_tree_d.separate_l (ip : Rd_entry_d i p R) (pay : It_payload_d p d L F) :
    (∀ K' H T' O' G', ¬ Ic_history_d Z ω T O G R K' α H T' O' G') ∧
    ∃ J, Ilc_parallel_d k ω α T O G R T O G R J ∧
      ∀ A' B, Ra_level_d A' X → M.IsLimitOrdinal α → It_wf_branch_d Z ω α T O G B →
        Ilc_branch_d Z ω c c z A A' α T O G R T O G R B J := by
  have tree := stage.stage.tree
  haveₛ⟨t,ta,succ⟩ := (tree.move_domain i).mp ⟨p,ip⟩
  haveₛ⟨J,sync,_⟩ := tree.parallel_self_l Z stage.stage.models
  exact ⟨fun _ _ _ _ _ hist => stage.history_padding_l CM root lim lx acc hist ta succ ip pay,
    J,sync,fun _ _ base bound wf => sync.limit_copy_l CM tree tree stage.stage.models stage.stage.models
      root ⟨β,lim.1,lx⟩ stage.zero root base bound wf⟩

omit stage in
/-- 在 ω 长的原树上，一份到真实极限秩段的根嵌入足以排除旧式可复制性，
无需给出工作树、共尾枝或迭代策略。 -/
theoremₛ Itq_tree_d.not_rank_copyable_l (tree : Itq_tree_d Z ω c z A ω T O G R P)
    (ip : Rd_entry_d i p R) (pay : It_payload_d p d L F)
    (cut : Smem_d I a D S) (map : Smap_d I ω c a X D π)
    (rank : V_d I θ D) (bound : M.IsLimitOrdinal θ) : ¬ It_copyable_d Z ω c T O G R := by
  intro copy
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,hist,_⟩ :=
    copy.rank_copy_l CM (D := X) tree.stage.tree root.1 cut map rank bound tree.zero
  exact (tree.separate_l CM root lim lx acc ip pay).1 _ _ _ _ _ hist

end YesMetaZFC.SetTheory.LargeCardinal
