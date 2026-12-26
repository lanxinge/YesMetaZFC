import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedTree
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RecordedSize
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RankBranch

/-! # 不可达支撑的复制历史只能经过填充 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d γ P i A t H D F p u α β : M.Domain}
variable {L Q T G N O z n : M.Domain}
variable {G' K' O' T' : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 旧式复制历史的工作侧要求不可达支撑。先收回复制所到的秩段，
再反射到所属站，得到每个较小秩层的真实编号。 -/
theoremₛ Ic_history_d.rank_support_l (tree : It_tree_d Z ω c α T O G R)
    (hist : Ic_history_d Z ω T O G R K' n H T' O' G')
    (ie : Rd_entry_d i e O) (mx : Smem_d I e N S) (tx : M.TransitiveSet N)
    (ta : M.mem t α) (tn : M.mem t n) (succ : M.SuccessorOf t i)
    (ip : Rd_entry_d i p R) (pay : It_payload_d p d L F) :
    M.mem L N ∧ M.IsLimitOrdinal L ∧ Sc_rank_size_d I N L := by
  have inn := hist.diagram.order.ordinal.transitive _ tn _ succ.predecessor_mem
  haveₛ⟨_,_,_,_,_,_,_,here,ie',_,row⟩ := hist.at_l Z inn
  obtain rfl := tree.diagram.model_function.2 _ _ _ ie ie'
  haveₛ⟨_,_,_,_,ll,_,_,_,_,_,_,_,big⟩ := hist.quality_l Z here ip pay tn succ (tree.steps _ _ ta succ)
  haveₛ⟨_,_,_,_,_,_,code,ma,_,small,outer,au,rank,limit,map⟩ := id row
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx.1 code
  haveₛ⟨_,src,_,_,_,_,closure⟩ := row.source_closure_l Z mx tx
  have tr := outer.source.transitive
  have cut := big.rank_l Z tr (outer.source.algebra_l k).pair au rank limit
    (map.1.1.output_mem_of_pairMember ll)
  have fixed := map.omega_l I Z tree.omega tx small.transitive mx ma src.omega_mem
  have card := cut.pull_l Z tree.omega mx ma map fixed ll
  exact ⟨map.1.1.input_mem_of_pairMember ll,card.limit_l k tx (src.algebra_l k).pair,
    (closure _ card).2⟩
end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (stage : Itq_tree_d Z ω c z A α T O G R P)
    (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include CM stage root lim lx acc

/-- 在可接受的有记录树上，旧式不可达复制历史只能经过填充。
这排除了用该类历史直接代替一般有记录树的移位复制。 -/
theoremₛ Itq_tree_d.history_padding_l
    (hist : Ic_history_d Z ω T O G R K' n H T' O' G')
    (tn : M.mem t n) (succ : M.SuccessorOf t i)
    (ip : Rd_entry_d i p R) (pay : It_payload_d p d L F) : False := by
  have tree := stage.stage.tree
  have models := stage.stage.models
  haveₛ⟨u,ua,su⟩ := (tree.move_domain _).mp ⟨p,ip⟩
  obtain rfl := Structure.SuccessorOf.eq Z.1 succ su
  have ia := tree.diagram.order.ordinal.transitive _ ua _ succ.predecessor_mem
  haveₛ⟨N,D,Y,node,row⟩ := stage.history.read ip pay
  haveₛ⟨_,_,ie,mx,tx⟩ := node.model_l Z tree.diagram models ia
  haveₛ⟨γ,lg,ln,good,_⟩ := node.limit_l CM tree models root lim lx acc stage.zero stage.labels ia
  haveₛ⟨inside,limit,rank⟩ := hist.rank_support_l Z tree ie mx tx ua tn succ ip pay
  exact row.not_rank_l Z tree.omega lg.1 ln good inside limit rank

end YesMetaZFC.SetTheory.LargeCardinal
