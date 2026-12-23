import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSuccessorCardinal

/-! # 因子图下旧层与短商共同计算的后继
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y d f g i r A t h w α U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 因子固定 r 以下全部序数，长商 Y 又与旧层 X 对旧集合的子集一致。
于是短商 U 中 w 的后继在 X 中仍是同一个后继，包括它恰等于 r 的情形。 -/
theoremₛ Ra_agree_d.fixed_successor_l (tx : M.TransitiveSet X) (cx : Rd_closed_d X)
    (level : Ra_level_d A Y) (same : Ra_agree_d d X Y)
    (tu : M.TransitiveSet U) (map : Ra_delta_map_d k U Y f) (co : Ra_cofinal_d Y f)
    (fix : ∀ i, M.mem i r → Rd_entry_d i i f) (card : Ra_card_d r X)
    (wr : M.mem w r) (next : Ra_card_d α U) (size : Ra_local_size_d w α U) :
    M.MemberSubset α r ∧ Ra_card_d α X ∧ Ra_local_size_d w α X := by
  haveₛ⟨_,oy,ly⟩ := id level
  have cy := (ja_value_closed_l K oy ly).1
  have big := same.card_l Z tx cx cy card
  haveₛ⟨sub,ay⟩ := map.fixed_successor_l Z tu level co fix big wr next size
  have ax : M.mem α X := by
    rcases KP.ordinal_trichotomy_l k next.2.1 card.2.1 with eq | lt | gt
    · exact eq.symm ▸ card.1
    · exact tx _ card.1 _ lt
    exact (KP.mem_irrefl_d k _ (sub _ gt)).elim
  refine ⟨sub,⟨ax,next.2.1,?_⟩,fun t ta => ?_⟩
  · rintro i ia ⟨g,gx,inj⟩
    exact ay.2.2 i ia ⟨g,same.sub _ gx,inj⟩
  haveₛ⟨g,gu,inj⟩ := size t ta
  haveₛ⟨h,hy,gh⟩ := map.inject.1.2.2 _ gu
  refine same.number_l Z cx cy (tx _ card.1 _ wr) (tx _ ax _ ta) ⟨h,hy,?_⟩
  transferₛ from inj via map.delta using [fix t (sub _ ta),fix w wr,gh,co_inj0_delta_l] reading co_inj0_sat_l

end YesMetaZFC.SetTheory.InnerModel
