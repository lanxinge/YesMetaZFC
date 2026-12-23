import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.StableLabels

/-! # 命中后各站的内部基数和遗传大小
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S d i x b r δ A V h α β B B' Q T c' W : M.Domain}
variable {G Q' r' O : M.Domain}

theoremₛ Itv_origin_d.before_l (k : M.Models KP) (ord : M.IsOrdinal i) (or' : M.IsOrdinal r')
    (orig : Itv_origin_d ω T O G R d r') (hit : Itp_reach_d ω T O G R r d)
    (ri : M.mem r i) : M.mem r' i := by
  rcases KP.ordinal_trichotomy_l k or' (ord.mem ri) with eq | lt | gt
  · exact eq.symm ▸ ri
  · exact ord.transitive _ ri _ lt
  exact (orig.2 _ gt hit).elim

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

/-- 一旦命中稳定基数，任一晚站中将它压小的单射都可返回最早命中站。 -/
theoremₛ Itv_stable_d.later_card_l (sv : Itv_stable_d ω T O G R δ d V)
    (hit : Itp_reach_d ω T O G R r d) (ri : M.mem r i) (bi : Rd_entry_d i b O)
    (key : KPair_d M b W S) : Ra_card_d d W := by
  haveₛ⟨r',c',Q',orig,rc,tag⟩ := sv.2.1
  have oa := tree.diagram.order.ordinal
  have late := orig.before_l k (oa.mem ((tree.diagram.model_domain _).mpr ⟨b,bi⟩))
    (oa.mem (orig.1.index_l Z tree)) hit ri
  have od := sv.2.2.2.1.2.1
  haveₛ⟨_,_,src,dst,back⟩ := orig.1.return_source_l CM tree models sel ordered od
    (od.transitive _ sv.2.2.1) (.inl rfl) late rc tag bi key
  exact back.card_l Z src dst sv.2.2.2.1

variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (diff : B ≠ B')
    (all : Itp_delta_d R δ)
include branch other diff all

/-- 在命中行之后，全部晚站对遗传大小至多 d 的对象有同一判断。
两个方向分别用较晚见证的回收和当前见证的回收。 -/
theoremₛ Itv_stable_d.later_hered_l (sv : Itv_stable_d ω T O G R δ d V)
    (hit : Itp_reach_d ω T O G R r d) (ri : M.mem r i) (bi : Rd_entry_d i b O)
    (key : KPair_d M b W S) (x : M.Domain) : Ra_hered_d d V x ↔ Ra_hered_d d W x := by
  haveₛ⟨r',c',Q',orig,rc,tag⟩ := sv.2.1
  have oa := tree.diagram.order.ordinal
  have late := orig.before_l k (oa.mem ((tree.diagram.model_domain _).mpr ⟨b,bi⟩))
    (oa.mem (orig.1.index_l Z tree)) hit ri
  have od := sv.2.2.2.1.2.1
  exact ⟨fun h => sv.persistent_l CM tree models sel ordered root lim lx acc branch other diff
    all orig h late bi key,orig.1.hered_back_l CM tree models sel root lim lx acc ordered od
      (od.transitive _ sv.2.2.1) (.inl rfl) late rc tag bi key⟩

end YesMetaZFC.SetTheory.LargeCardinal
