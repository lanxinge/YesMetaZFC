import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonHeight

/-! # 在共同载体中读取任意稳定点上的有限元关系
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S d f P i x y a b δ A V t h H w α β : M.Domain}
variable {μ C J Q s T W G O K : M.Domain}

/-- 在更高的稳定站 W 内截到它的基数层 J。该层含 V 所需的全部有限列；
W 在这个层上的任意子集都是共同载体 C 的一个元素。 -/
structure Itv_window_d (I : kpair_convention_l.Interpretation M) (ω d V C W J K S : M.Domain) : Prop where
  source : Ep_source_d I ω d K W S
  same : Ea_agree_d ω d V W
  transitive : M.TransitiveSet J
  closed : Rd_closed_d J
  index : M.mem d J
  words : M.mem K J
  power : ∀ x, M.mem x W → M.MemberSubset x K → M.mem x J
  small : ∀ x, M.mem x W → M.MemberSubset x J → M.mem x C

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

theoremₛ Itv_stable_d.window_l (sv : Itv_stable_d ω T O G R δ d V) :
    ∃ W J K S, Itv_window_d I ω d V C W J K S := by
  haveₛ⟨μ,W,dm,sw⟩ := cof d sv.1
  haveₛ⟨both,_,K,S,src⟩ := sv.raise_l CM tree models sw dm
  haveₛ⟨_,_,full⟩ := sw.source_l CM tree models
  haveₛ⟨A,a,oa,lw,aw⟩ := sw.2.1.level_l CM tree models root lim lx acc
  have hw := tree.omega
  have wm := sw.2.2.1
  have card := sw.2.2.2.1
  have lm := card.limit_l Z hw oa lw wm
  haveₛ⟨b,J,ba,lb,lj,ht⟩ := card.level_l Z hw oa lw wm
  have jw := ja_value_mem_l (ZF.models_kpi_l Z) ba lj lw
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lj
  have dj := ((ht _).mp dm).1
  haveₛ⟨H,hj,words⟩ := ja_fseq_space_l Z hw lb lj ((ht _).mp wm).1 dj
  obtain rfl := Z.1.eq_of_same_members K H fun t => (src.finite_l k t).trans (words t).symm
  haveₛ⟨f,fw,inj⟩ := ja_level_number_l Z hw lb.1 lj lm ht oa lw jw
  refine ⟨W,J,K,S,src,both,tr,(ja_value_closed_l (ZF.models_kpi_l Z) lb.1 lj).1,dj,hj,?_,?_⟩
  · exact fun x xw sub => card.subset_l Z hw oa lw ba lb lj ht aw hj xw sub
  exact fun x xw sub => (common _).mpr ⟨μ,W,sw,full.hered_l Z lm jw tr fw inj xw sub⟩

include ord

/-- 一件公共对象和一张给定低表可同时在某个更高站读取。 -/
theoremₛ Itv_stable_d.later_l (sv : Itv_stable_d ω T O G R δ d V) (xc : M.mem x C) :
    ∃ W K S, M.mem x W ∧ Ep_source_d I ω d K W S ∧ Ea_subset_d ω d W V := by
  haveₛ⟨μ,W,dm,sw,xw⟩ := common.later_l CM tree models root lim lx acc ord cof xc sv.1
  haveₛ⟨both,_,K,S,src⟩ := sv.raise_l CM tree models sw dm
  exact ⟨W,K,S,xw,src,fun _ _ _ w s b => (both _ _ _ w s b).mpr⟩

theoremₛ Itv_stable_d.tests_l (sv : Itv_stable_d ω T O G R δ d V) :
    Ek_test_d ω d V x ↔ Ek_test_d ω d C x := by
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  constructor
  · intro test
    haveₛ⟨W,J,K,S,cut⟩ := sv.window_l CM tree models root lim lx acc cof common
    have low := ((Ek_test_d.word_l k (src.finite_l k)).mp test).2
    have xw := cut.same.subset_l.words_l Z src cut.source sv.2.2.2.1.2.1 test.1 low
    have xk := ((Ek_test_d.word_l k (cut.source.finite_l k)).mp test).2
    exact ⟨cut.small _ xw fun y h => cut.transitive _ cut.words _ (xk _ h),test.2⟩
  intro test
  haveₛ⟨_,_,_,xw,dst,back⟩ := sv.later_l CM tree models root lim lx acc ord cof common test.1
  have low := ((Ek_test_d.word_l k (dst.finite_l k)).mp test).2
  exact ⟨back.words_l Z dst src sv.2.2.2.1.2.1 xw low,test.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
