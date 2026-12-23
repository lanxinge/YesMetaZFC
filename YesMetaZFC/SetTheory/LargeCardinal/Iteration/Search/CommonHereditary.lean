import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonRows
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorHeight

/-! # 把共同载体中的小性见证读回稳定站
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d f P i x a b δ V p α β μ C Q T U W : M.Domain}
variable {G θ O m : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d P β X) (acc : Ra_acceptable_d k P β)
include root lim lx acc
variable (ord : M.IsOrdinal δ) (cof : Itv_unbounded_d ω T O G R δ)
    (common : Itv_common_d ω T O G R δ C)
include cof common
variable (sv : Itv_stable_d ω T O G R δ d V)
include ord sv

/-- 若共同载体已给出一个小性见证，只需将编号图放到较高站。
小传递集本身是图的定义域，可在该站还原。 -/
theoremₛ Itv_stable_d.hereditary_l (small : Ra_hered_d d C x) : Ra_hered_d d V x := by
  haveₛ⟨U,_,tr,xu,f,fc,inj⟩ := small
  haveₛ⟨μ,W,dm,sw,fw⟩ := common.later_l CM tree models root lim lx acc ord cof fc sv.1
  haveₛ⟨_,_,dst⟩ := sw.source_l CM tree models
  haveₛ⟨b,m⟩ := dst.code
  have uw := sc_function_domain_mem_l Z tree.omega dst.transitive m dst.theory fw inj.1
  exact (sv.hered_l CM tree models root lim lx acc sw dm).mpr ⟨U,uw,tr,xu,f,fw,inj⟩

/-- 低于或等于稳定点的内部基数，也在共同载体里保持为基数。 -/
theoremₛ Itv_stable_d.lower_card_l (card : Ra_card_d θ V) (sub : M.MemberSubset θ d) :
    Ra_card_d θ C := by
  have td := KP.ordinal_mem_transitive_of_subset_l k card.2.1 (ord.mem sv.1) sub ord.transitive sv.1
  refine ⟨common.ordinal_l CM tree models cof td,card.2.1,?_⟩
  rintro i it ⟨f,fc,inj⟩
  refine card.2.2 i it ⟨f,?_,inj⟩
  refine (sv.relation_l CM tree models root lim lx acc ord cof common ?_).mpr fc
  intro p pf
  haveₛ⟨a,at',b,bi,key⟩ := inj.1.1 _ pf
  exact ⟨a,sub _ at',b,sub _ (card.2.1.transitive _ it _ bi),key⟩

/-- 任一收录的 d 子集在原作用段中也存在。 -/
theoremₛ Itv_stable_d.set_l (xc : M.mem x C) (sub : M.MemberSubset x d) : M.mem x V := by
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  haveₛ⟨_,_,_,xw,dst,back⟩ := sv.later_l CM tree models root lim lx acc ord cof common xc
  exact back.set_l Z dst src xw sub

end YesMetaZFC.SetTheory.LargeCardinal
