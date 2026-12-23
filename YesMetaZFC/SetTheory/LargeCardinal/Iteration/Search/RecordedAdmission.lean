import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedHistory
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedReach
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.IndexSelection

/-! # 从供体的被动记录消去实际选行检查
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d γ P i x b A z h F p α β B L Q : M.Domain}
variable {T U G N ξ ζ N' O : M.Domain}

/-- 有一个相同临界点的旧行，其行号就是自身 d⁺ 的上界，
所有较小序数都在行号层中被压到了 d。 -/
def Itq_full_d (l : M.Models KP) (ω O R P ζ d : M.Domain) : Prop :=
  ∃ ξ p L F N B X, M.mem ξ ζ ∧ Rd_entry_d ξ p R ∧ It_payload_d p d L F ∧
    Itp_node_d O P ξ N B ∧ Eg_record_d l ω B L d F X ∧ Ra_local_size_d d L X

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

/-- 新行的索引检查只剩同临界点旧行的长度比较和旧行号层的编号。
模型间的基数保持与实际生成元的计算均已消去。 -/
theoremₛ Itq_history_d.admit_iff_l (zb : Rd_entry_d ζ b O) (code : KPair_d M b N S) :
    Itp_admit_d ω T O G R ζ N d L ↔
      (∀ ξ, M.mem ξ ζ → ∀ p U F, Rd_entry_d ξ p R → It_payload_d p d U F →
        M.MemberSubset U L) ∧ ¬ Itq_full_d k ω O R P ζ d := by
  have za := (tree.diagram.model_domain _).mpr ⟨b,zb⟩
  have read {ξ p U F N' B Y} (xz : M.mem ξ ζ) (xp : Rd_entry_d ξ p R)
      (pay : It_payload_d p d U F) (node : Itp_node_d O P ξ N' B)
      (row : Eg_record_d k ω B U d F Y) :
      (∀ x, M.mem x U → Itp_reach_d ω T O G R ξ x) ↔ Ra_local_size_d d U Y := by
    have xa := tree.diagram.order.ordinal.transitive _ za _ xz
    haveₛ⟨γ,lg,ln,good,_⟩ := node.limit_l CM tree models root lim lx acc empty pred xa
    haveₛ⟨_,_,_,_,_,_,_,sj,edge⟩ := tree.used_l CM models P xp pay
    exact edge.full_reach_iff_l Z tree models sj node lg.1 ln good row
  constructor
  · intro check
    refine ⟨fun _ h _ _ _ xp used => (check _ h _ _ _ xp used).1,?_⟩
    rintro ⟨ξ,p,U,F,N',B,Y,xz,xp,pay,node,row,small⟩
    haveₛ⟨_,_,x,xu,miss⟩ := check _ xz _ _ _ xp pay
    exact miss ((read xz xp pay node row).mpr small x xu)
  rintro ⟨sub,no⟩ ξ xz p U F xp pay
  have keep := hist.cards_l CM tree models sel root lim lx acc empty pred
  haveₛ⟨N',B,Y,node,row⟩ := hist.read xp pay
  refine ⟨sub _ xz _ _ _ xp pay,keep za xz ⟨p,d,F,xp,pay⟩ _ _ _ zb code,?_⟩
  exact Classical.byContradiction fun all => no ⟨ξ,p,U,F,N',B,Y,xz,xp,pay,node,row,
    (read xz xp pay node row).mp fun x xu => Classical.byContradiction fun miss => all ⟨x,xu,miss⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
