import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.StableTests
import YesMetaZFC.SetTheory.LargeCardinal.Extender.HereditaryTransfer

/-! # 稳定临界点的遗传小集组成共同载体
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S d P i x y a b δ A V n h D α β μ B : M.Domain}
variable {C Q s T U W G O K : M.Domain}

section
variable (k₀ : M.Models KP)

/-- 只从树读出的共同载体。允许各站用不同的 Jensen 谓词。 -/
set_predicate Itv_common_d / itv_common_m (ω T O G R δ C) in M using k₀,k₀.1 :=
  ⟪∀ x, x ∈ C ↔ ∃ d V, Itv_stable_d(ω,T,O,G,R,δ,d,V) ∧ Ra_hered_d(d,V,x)⟫

set_predicate Itv_unbounded_d / itv_unbounded_m (ω T O G R δ) in M using k₀,k₀.1 :=
  ⟪∀ x ∈ δ, ∃ d V, x ∈ d ∧ Itv_stable_d(ω,T,O,G,R,δ,d,V)⟫
end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 整个载体包含在模型列的传递闭包里。 -/
theoremₛ itv_common_l (ω T O G R δ : M.Domain) : ∃ C, Itv_common_d ω T O G R δ C := by
  haveₛ⟨U,tr,ou,_⟩ := ZF.tc_exists_l I Z O
  letₛ C := ⟪x ∈ U | ∃ d V, Itv_stable_d(ω,T,O,G,R,δ,d,V) ∧ Ra_hered_d(d,V,x)⟫ with read
  refine ⟨C,fun x => (read x).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨d,V,⟨_,⟨i,b,S,_,ib,key⟩,_⟩,D,dv,_,xd,_⟩
  have bu := (rd_entry_transitive_l tr ou ib).2
  exact tr D (tr V (key.mem_l M tr bu).1 D dv) _ xd

omit Z in
theoremₛ Itv_common_d.transitive_l (common : Itv_common_d ω T O G R δ C) : M.TransitiveSet C := by
  intro x xc y yx
  haveₛ⟨d,V,sv,D,dv,tr,xd,small⟩ := (common _).mp xc
  exact (common y).mpr ⟨d,V,sv,D,dv,tr,tr _ xd _ yx,small⟩

omit Z in
theoremₛ Itv_common_d.unique_l (ext : Extensional M) (common : Itv_common_d ω T O G R δ C)
    (other : Itv_common_d ω T O G R δ D) : C = D :=
  ext.eq_of_same_members C D fun x => (common x).trans (other x).symm
end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ Itv_stable_d.raise_l (sv : Itv_stable_d ω T O G R δ d V)
    (sw : Itv_stable_d ω T O G R δ μ W) (dm : M.mem d μ) :
    Ea_agree_d ω d V W ∧ Ra_card_d d W ∧ ∃ K S, Ep_source_d I ω d K W S := by
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  haveₛ⟨_,S,dst⟩ := sw.source_l CM tree models
  have both := sv.2.2.2.2 _ sw.1 dm W sw.2.1
  have card := sv.2.2.2.1
  haveₛ⟨K,upper⟩ := both.subset_l.alphabet_l Z src dst card.2.1
  have back : Ea_subset_d ω d W V := fun n D X nw s h => (both _ _ _ nw s h).mpr
  exact ⟨both,back.card_l Z upper src card,K,S,upper⟩

variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d P β X) (acc : Ra_acceptable_d k P β)
include root lim lx acc

theoremₛ Itv_stable_d.hered_l (sv : Itv_stable_d ω T O G R δ d V)
    (sw : Itv_stable_d ω T O G R δ μ W) (dm : M.mem d μ) :
    Ra_hered_d d V x ↔ Ra_hered_d d W x := by
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  haveₛ⟨both,_,_,_,dst⟩ := sv.raise_l CM tree models sw dm
  haveₛ⟨A,a,oa,lv,_⟩ := sv.2.1.level_l CM tree models root lim lx acc
  haveₛ⟨B,b,ob,lw,_⟩ := sw.2.1.level_l CM tree models root lim lx acc
  have back : Ea_subset_d ω d W V := fun n D X nw s h => (both _ _ _ nw s h).mpr
  exact ⟨both.subset_l.hered_l Z src dst oa lv ob lw,back.hered_l Z dst src ob lw oa lv⟩

theoremₛ Itv_common_d.eventually_l (common : Itv_common_d ω T O G R δ C) (xc : M.mem x C) :
    ∃ d, M.mem d δ ∧ ∀ μ W, Itv_stable_d ω T O G R δ μ W → M.mem d μ → M.mem x W := by
  haveₛ⟨d,V,sv,small⟩ := (common _).mp xc
  refine ⟨d,sv.1,?_⟩
  intro μ W sw dm
  haveₛ⟨D,dw,_,xd,_⟩ := (sv.hered_l CM tree models root lim lx acc sw dm).mp small
  haveₛ⟨_,_,src⟩ := sw.source_l CM tree models
  exact src.transitive _ dw _ xd

end YesMetaZFC.SetTheory.LargeCardinal
