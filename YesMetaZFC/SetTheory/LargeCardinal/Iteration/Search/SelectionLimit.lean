import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.SelectedApplication
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Padding

/-! # 添加极限节点和填充节点时保持行号与前驱规则
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j d i x b t h H F q p u v α β B L : M.Domain}
variable {T U G N ξ ζ T' G' R' O : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {O' : M.Domain}
theoremₛ It_limit_extension_d.prefix_l (ext : It_limit_extension_d Z ω c α T O G R B β T' O' G') :
    Itp_prefix_d α T O G R T' O' G' R := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,read,_⟩ := ext.limit
  exact ⟨fun v t ta => (ext.order v t).trans (or_iff_left fun h => KP.mem_irrefl_d k α (h.1 ▸ ta)),
    fun i e ie => (read i e).mpr (.inl ie),ext.old_maps,fun _ _ e => e⟩

theoremₛ It_limit_extension_d.models_l (ext : It_limit_extension_d Z ω c α T O G R B β T' O' G')
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e) :
    ∀ i e, Rd_entry_d i e O' → It_mem_d I e := by
  haveₛ⟨_,_,_,_,_,_,d,Y,S,_,_,_,_,md,ty,_,read,_⟩ := ext.limit
  intro i e ie
  rcases (read i e).mp ie with old | ⟨_,rfl⟩
  · exact models _ _ old
  · exact ⟨Y,S,md,ty⟩

variable (stage : Itp_tree_d Z ω c α T O G R)
include stage

/-- 在任意良基共尾枝上添加极限节点。操作列没有新增行，
原前驱判据仍从同一批实际代表读出。 -/
theoremₛ Itp_tree_d.limit_l (lim : M.IsLimitOrdinal α)
    (wf : It_wf_branch_d Z ω α T O G B) :
    ∃ β T' O' G', It_limit_extension_d Z ω c α T O G R B β T' O' G' ∧
      Itp_tree_d Z ω c β T' O' G' R := by
  obtain ⟨tree,models,sel,idx⟩ := stage
  haveₛ⟨β,T',O',G',ext⟩ := it_wf_branch_extend_l Z tree lim wf
  have keep := ext.prefix_l Z
  refine ⟨β,T',O',G',ext,ext.tree,ext.models_l Z models,?_,?_⟩
  · intro j _ ξ i p d L F sj pred xp pay
    haveₛ⟨u,ua,su⟩ := (tree.move_domain ξ).mp ⟨_,xp⟩
    obtain rfl := Structure.SuccessorOf.eq Z.1 sj su
    exact keep.chosen_l Z tree ext.tree sel ua sj pred xp pay
  · intro ζ q d U H b N S zq used zb key
    exact keep.old_index_l Z tree ext.tree idx zq used zb key

theoremₛ Itp_tree_d.pad_l (succ : M.SuccessorOf α ξ) :
    ∃ β T' O' G' R', Itp_tree_d Z ω c β T' O' G' R' ∧ It_extension_d α ξ ξ T O G R β T' O' G' R' ∧
      ∀ p, Rd_entry_d ξ p R' → ∀ x, ¬ M.mem x p := by
  obtain ⟨tree,models,sel,idx⟩ := stage
  haveₛ⟨β,T',O',G',R',d,_,_,next,ext,xd,ad,_,_,_,pad⟩ := it_pad_l Z tree succ
  haveₛ⟨p,xp⟩ := (next.move_domain _).mpr ⟨_,ext.1.predecessor_mem,succ⟩
  haveₛ⟨Y,S,md,_⟩ := models _ _ xd
  refine ⟨β,T',O',G',R',⟨next,ext.membership_l Z tree next models ad (models _ _ xd),?_,?_⟩,ext,pad⟩
  · apply (ext.selection_l Z tree next succ succ.predecessor_mem sel xp).mpr
    intro d L F pay
    haveₛ⟨u,up⟩ := pay.nonempty_l
    exact (pad _ xp _ up).elim
  · apply (ext.indexed_l Z tree next idx xp xd md.1.1).mpr
    intro d L F pay
    haveₛ⟨u,up⟩ := pay.nonempty_l
    exact (pad _ xp _ up).elim

end YesMetaZFC.SetTheory.LargeCardinal
