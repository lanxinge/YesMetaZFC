import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptanceImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetAgreement

/-! # 共尾图固定段上的后继基数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y d f g P i b r A t h w α U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 上层的内部编号只要两端都在低层，编号本身也能截回低层。 -/
theoremₛ Ra_agree_d.number_l (cx : Rd_closed_d X) (cy : Rd_closed_d Y)
    (same : Ra_agree_d d X Y) (wx : M.mem w X) (rx : M.mem r X)
    (num : Ra_number_d w Y r) : Ra_number_d w X r := by
  haveₛ⟨f,fy,inj⟩ := num
  haveₛ⟨P,px,prod⟩ := ja_prod_l k cx rx wx
  exact ⟨f,same.subset_l k cx cy px fy (fun _ h => (prod _).mpr (inj.1.1 _ h)),inj⟩

/-- 两个传递层在旧集合的子集上一致，则旧序数的基数性向上保持。
只要两侧的有限基闭性和一处幂集一致性。 -/
theoremₛ Ra_agree_d.card_l (tx : M.TransitiveSet X) (cx : Rd_closed_d X) (cy : Rd_closed_d Y)
    (same : Ra_agree_d d X Y) (card : Ra_card_d r X) : Ra_card_d r Y := by
  refine ⟨same.sub _ card.1,card.2.1,fun i ir num => ?_⟩
  exact card.2.2 _ ir (same.number_l Z cx cy (tx _ card.1 _ ir) card.1 num)

/-- 即使 r 本身被移动，像端 r 的基数性也能沿逐点固定其元素的图反射。 -/
theoremₛ Ra_delta_map_d.fixed_card_l (lev : Ra_level_d A Y) (map : Ra_delta_map_d k U Y f)
    (fix : ∀ i, M.mem i r → Rd_entry_d i i f) (card : Ra_card_d r Y) (ru : M.mem r U) :
    Ra_card_d r U := by
  refine ⟨ru,card.2.1,?_⟩
  haveₛ⟨b,_,rb⟩ := map.inject.1.2.2 _ ru
  have sub : M.MemberSubset r b := by
    intro i ir
    transferₛ from ir via map.delta using [fix _ ir,rb] reading Formula.satisfies_mem_iff
  rintro w wr ⟨g,gu,inj⟩
  haveₛ⟨h,hy,gh⟩ := map.inject.1.2.2 _ gu
  have lift : Co_inj0_d b w h := by
    transferₛ from inj via map.delta using [rb,fix _ wr,gh,co_inj0_delta_l] reading co_inj0_sat_l
  haveₛ⟨_,oa,ly⟩ := lev
  haveₛ⟨t,ty,small⟩ := ja_restrict_injection_l Z oa ly hy card.1
    (map.inject.1.output_mem_of_pairMember (fix _ wr)) ((co_inj0_iff_l k).mp lift) sub
  exact card.2.2 _ wr ⟨t,ty,(co_inj0_iff_l k).mpr small⟩

/-- 图逐点固定 r 以下的序数。若 r 在目标中是基数，源中 w 的后继基数
不能越过 r，且它作为同一个序数在目标中仍是基数。允许 f(r) 大于 r。 -/
theoremₛ Ra_delta_map_d.fixed_successor_l (tu : M.TransitiveSet U)
    (lev : Ra_level_d A Y) (map : Ra_delta_map_d k U Y f) (co : Ra_cofinal_d Y f)
    (fix : ∀ i, M.mem i r → Rd_entry_d i i f) (card : Ra_card_d r Y)
    (wr : M.mem w r) (next : Ra_card_d α U) (local' : Ra_local_size_d w α U) :
    M.MemberSubset α r ∧ Ra_card_d α Y := by
  rcases KP.ordinal_trichotomy_l k next.2.1 card.2.1 with eq | lt | gt
  · subst α
    exact ⟨fun _ h => h,card⟩
  · exact ⟨card.2.1.transitive _ lt,map.card_l Z tu co (fix _ lt) next⟩
  have low := map.fixed_card_l Z lev fix card (tu _ next.1 _ gt)
  exact (low.2.2 w wr (local' r gt)).elim

end YesMetaZFC.SetTheory.InnerModel
