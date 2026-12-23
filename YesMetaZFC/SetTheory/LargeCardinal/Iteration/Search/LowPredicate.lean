import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchEnd
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchFixed
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.PredicateCone
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 临界点下有界谓词在枝极限中不动
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j d g P i x y a b V h H D F p u v : M.Domain}
variable {α E B B' L T U W G ξ O : M.Domain}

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
variable (last : It_end_d Z ω α T O G B e Y S H)
    (step : Itp_edge_d k ω T O G R P i j V D W E h d L F) (jb : M.mem j B)
    (ig : Rd_entry_d i g H)
include last step jb ig

/-- 本次作用固定临界点以下的每一项，其后的极限腿又固定临界点及以下各点。 -/
theoremₛ Itp_edge_d.end_fixed_l : ∀ x, M.mem x d → Rd_entry_d x x g := by
  haveₛ⟨ξ,p,sj,xp,pay⟩ := step.used
  haveₛ⟨_,_,_,dn,reach⟩ := tree.natural_l CM models xp pay
  haveₛ⟨_,crit,_⟩ := step.action.critical
  haveₛ⟨v,jv⟩ := (last.cone.domain _).mp jb
  have same := ((reach _).mp dn).cone_l CM tree models sel ordered last.branch last.cone
    last.model last.transitive crit.ordinal sj.predecessor_mem jb jv
  exact fun x xd => last.cone.commute _ _ _ _ _ step.map ig jv _ _ _ (crit.fixed _ xd) (same.2 _ xd)

end YesMetaZFC.SetTheory.LargeCardinal
