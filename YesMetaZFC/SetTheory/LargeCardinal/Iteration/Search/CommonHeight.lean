import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonCarrier

/-! # 共同载体的精确序数高度和内部基数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d f g P i x a r δ A V h α β μ C Q T : M.Domain}
variable {W G O m : M.Domain}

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

omit root lim lx acc in
theoremₛ Itv_common_d.ordinal_l (xd : M.mem x δ) : M.mem x C := by
  haveₛ⟨d,V,xv,sv⟩ := cof _ xd
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  haveₛ⟨c,m⟩ := src.code
  haveₛ⟨f,fv,fn,read⟩ := sc_identity_l Z tree.omega src.transitive m src.theory src.cardinal_mem
  refine (common _).mpr ⟨d,V,sv,d,src.cardinal_mem,sv.2.2.2.1.2.1.transitive,xv,f,fv,
    (co_inj0_iff_l k).mpr ⟨fn0_function_l k fn,?_⟩⟩
  exact fun _ _ _ xy uy => ((read _ _).mp xy).2.trans ((read _ _).mp uy).2.symm

include ord

/-- 若共同载体中有序数 x ≥ δ，其小传递容器将压小某个较高的稳定基数。 -/
theoremₛ Itv_common_d.height_l : Ra_height_d δ C := by
  intro x
  refine ⟨fun h => ⟨common.ordinal_l CM tree models cof h,ord.mem h⟩,?_⟩
  rintro ⟨xc,ox⟩
  haveₛ⟨d,V,sv,small⟩ := (common _).mp xc
  haveₛ⟨μ,W,dm,sw⟩ := cof _ sv.1
  haveₛ⟨T,tw,tr,xt,f,fw,idx⟩ := (sv.hered_l CM tree models root lim lx acc sw dm).mp small
  have card := sw.2.2.2.1
  haveₛ⟨A,a,oa,lw,_⟩ := sw.2.1.level_l CM tree models root lim lx acc
  have mx : M.mem μ x → False := by
    intro lt
    have mt := tr _ xt _ lt
    have dw := ja_value_trans_l (ZF.models_kpi_l Z) lw _ card.1 _ dm
    haveₛ⟨g,gw,inj⟩ := ja_restrict_injection_l Z oa lw fw card.1 dw
      ((co_inj0_iff_l k).mp idx) (tr _ mt)
    exact card.2.2 _ dm ⟨g,gw,(co_inj0_iff_l k).mpr inj⟩
  rcases KP.ordinal_trichotomy_l k ox ord with eq | lt | gt
  · exact (mx (eq.symm ▸ sw.1)).elim
  · exact lt
  exact (mx (ox.transitive _ gt _ sw.1)).elim

theoremₛ Itv_common_d.later_l (xc : M.mem x C) (ad : M.mem a δ) :
    ∃ μ W, M.mem a μ ∧ Itv_stable_d ω T O G R δ μ W ∧ M.mem x W := by
  haveₛ⟨r,rd,late⟩ := common.eventually_l CM tree models root lim lx acc xc
  rcases ord.compare_eq_l Z.1 rd ad with eq | lt | gt
  · haveₛ⟨μ,W,am,sw⟩ := cof _ ad
    exact ⟨μ,W,am,sw,late _ _ sw (eq.symm ▸ am)⟩
  · haveₛ⟨μ,W,am,sw⟩ := cof _ ad
    exact ⟨μ,W,am,sw,late _ _ sw ((ord.mem sw.1).transitive _ am _ lt)⟩
  haveₛ⟨μ,W,rm,sw⟩ := cof _ rd
  exact ⟨μ,W,(ord.mem sw.1).transitive _ rm _ gt,sw,late _ _ sw rm⟩

theoremₛ Itv_stable_d.card_l (sv : Itv_stable_d ω T O G R δ d V) : Ra_card_d d C := by
  refine ⟨common.ordinal_l CM tree models cof sv.1,ord.mem sv.1,?_⟩
  rintro i id' ⟨f,fc,inj⟩
  haveₛ⟨μ,W,dm,sw,fw⟩ := common.later_l CM tree models root lim lx acc ord cof fc sv.1
  exact (sv.raise_l CM tree models sw dm).2.1.2.2 i id' ⟨f,fw,inj⟩

end YesMetaZFC.SetTheory.LargeCardinal
