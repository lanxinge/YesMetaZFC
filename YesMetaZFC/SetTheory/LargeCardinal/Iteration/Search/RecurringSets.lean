import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchStation
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonCarrier

/-! # 沿枝重现与沿时间回收遗传小集合
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {K K' ω X c e R S d i x b r δ A V n t h D u α β μ B : M.Domain}
variable {B' Q T c' U W G Q' W' O m : M.Domain}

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

/-- 在指定枝的任意尾部，用原来的 d 再次见证同一 x 的遗传大小。
保留命中行在该站之前这一事实，以便在极限腿上还原 x。 -/
theoremₛ Itv_stable_d.recur_l (branch : It_branch_d α T B) (other : It_branch_d α T B')
    (ne : B ≠ B') (all : Itp_delta_d R δ) (sv : Itv_stable_d ω T O G R δ d V)
    (small : Ra_hered_d d V x) (ta : M.mem t α) :
    ∃ i r b W S, M.mem i B ∧ M.mem t i ∧ M.mem r i ∧ Itp_reach_d ω T O G R r d ∧
      Rd_entry_d i b O ∧ Smem_d I b W S ∧ Ra_hered_d d W x := by
  haveₛ⟨r,_,_,first,_⟩ := sv.2.1
  haveₛ⟨i,μ,W,b,S,ib,ti,ri,dm,md,origin,bi,mw,tw⟩ :=
    branch.late_station_l CM tree models sel other ne all first.1 ta
  have next : Itv_station_d ω T O G R μ W := ⟨i,b,S,origin,bi,mw.1.1⟩
  have same := (sv.2.2.2.2 _ md dm W next).subset_l
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  haveₛ⟨W',S',_,m,dst⟩ := (tree.sources _ _ bi).mem_l Z ⟨W,S,mw,tw⟩
  obtain ⟨hW,hS⟩ := smdl_unique_l I m.1 mw.1
  subst W' S'
  haveₛ⟨_,end'⟩ := same.alphabet_l Z src dst sv.2.2.2.1.2.1
  haveₛ⟨_,_,oa,lv,_⟩ := sv.2.1.level_l CM tree models root lim lx acc
  haveₛ⟨_,_,ob,lw,_⟩ := next.level_l CM tree models root lim lx acc
  exact ⟨i,r,b,W,S,ib,ti,ri,first.1,bi,mw,same.hered_l Z src end' oa lv ob lw small⟩

omit root lim lx acc in
/-- 晚站内按 d 编号的传递集可以沿操作时间回到从命中行开始的任意中间站。
中间站不必是晚站的树祖先。 -/
theoremₛ Itp_reach_d.return_source_l (ordered : Itp_length_order_d O R)
    (hit : Itp_reach_d ω T O G R r d) (od : M.IsOrdinal d) (low : M.MemberSubset ω d)
    (old : r = u ∨ M.mem r u) (ui : M.mem u i) (cu : Rd_entry_d u c' O) (tag : KPair_d M c' V Q')
    (bi : Rd_entry_d i b O) (key : KPair_d M b W S) :
    ∃ K K', Ep_source_d I ω d K W S ∧ Ep_source_d I ω d K' V Q' ∧ Ea_subset_d ω d W V := by
  haveₛ⟨_,family⟩ := tree.diagram.family_l Z
  have ia := (tree.diagram.model_domain _).mpr ⟨b,bi⟩
  have ri := old.elim (fun eq => eq.symm ▸ ui)
    (fun ru => (tree.diagram.order.ordinal.mem ia).transitive _ ui _ ru)
  have read t : Ep_at_d O i t ↔ M.mem t W := ep_at_read_l family bi key
  have dw := (read d).mp (tree.present_l CM models sel (ordered.strict_l Z tree) ia _ ri _ hit)
  have back : Ea_subset_d ω d W V := by
    intro n D U nw sp sub uw
    exact (ep_at_read_l family cu tag).mp (hit.return_l CM tree models sel ordered old
      (.inr ui) ia ((read _).mpr uw) nw fun _ h => (sp _).mp (sub _ h))
  haveₛ⟨_,_,_,mw,dst⟩ := (tree.sources _ _ bi).mem_l Z (models _ _ bi)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M mw.1.1 key
  haveₛ⟨_,_,_,mv,src⟩ := (tree.sources _ _ cu).mem_l Z (models _ _ cu)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M mv.1.1 tag
  haveₛ⟨K,upper⟩ := dst.rebase_l dw low
    (sc_ordinal_small_l Z tree.omega dst.transitive mw dst.theory dw od)
  haveₛ⟨K',lower⟩ := back.alphabet_l Z upper src od
  exact ⟨K,K',upper,lower,back⟩

theoremₛ Itp_reach_d.hered_back_l (ordered : Itp_length_order_d O R)
    (hit : Itp_reach_d ω T O G R r d) (od : M.IsOrdinal d) (low : M.MemberSubset ω d)
    (old : r = u ∨ M.mem r u) (ui : M.mem u i) (cu : Rd_entry_d u c' O) (tag : KPair_d M c' V Q')
    (bi : Rd_entry_d i b O) (key : KPair_d M b W S) (small : Ra_hered_d d W x) :
    Ra_hered_d d V x := by
  haveₛ⟨_,_,upper,lower,back⟩ := hit.return_source_l CM tree models sel ordered od low old ui cu tag bi key
  haveₛ⟨_,_,mw,_⟩ := models _ _ bi
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M mw.1.1 key
  haveₛ⟨_,_,mv,_⟩ := models _ _ cu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M mv.1.1 tag
  haveₛ⟨_,_,_,oa,lv,_⟩ := tree.acceptable_l CM models root lim lx acc cu mv
  haveₛ⟨_,_,_,ob,lw,_⟩ := tree.acceptable_l CM models root lim lx acc bi mw
  exact back.hered_l Z upper lower ob lw oa lv small

end YesMetaZFC.SetTheory.LargeCardinal
