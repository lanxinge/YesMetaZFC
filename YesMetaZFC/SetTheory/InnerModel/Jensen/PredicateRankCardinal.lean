import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCardinal
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.CumulativeRelativeClosure

/-! # 传递秩段中的内基数反射 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j f i x a b A p α ρ y η : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 工作站中的压缩单射是两个秩段内序数之间的关系。只要秩高为极限，
整张图也在同一秩段中，故秩段不会误判其内部序数的基数性。 -/
theoremₛ Ra_card_d.rank_l (ty : M.TransitiveSet Y) (ay : M.mem A Y)
    (rank : Vr_d Y α A) (lim : M.IsLimitOrdinal α) (card : Ra_card_d b A) :
    Ra_card_d b Y := by
  refine ⟨ty _ ay _ card.1,card.2.1,?_⟩
  rintro i ib ⟨f,fy,inj⟩
  have ia := rank.transitive_l ty ay _ card.1 _ ib
  have fn := fn0_of_function_l k ((co_inj0_iff_l k).mp inj).1
  apply card.2.2 _ ib
  refine ⟨f,rank.relation_mem_l ty ay lim card.1 ia fy ?_,inj⟩
  intro p pf
  haveₛ⟨x,y,pair⟩ := ((co_inj0_iff_l k).mp inj).1.1.1 _ pf
  haveₛ⟨xb,yi⟩ := fn.bound_l (show Rd_entry_d x y f from ⟨p,pair,pf⟩)
  exact ⟨x,xb,y,yi,pair⟩

/-- 纯集合语言的完全初等图保持内基数。 -/
theoremₛ Smap_d.pure_cards_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (ta : M.TransitiveSet A) (mx : Smem_d I c X R) (ma : Smem_d I a A S)
    (map : Smap_d I ω c a X A j) : Ra_delta_map_d k X A j ∧ Ra_cards_d X A j := by
  have small : Ra_delta_map_d k X A j := ⟨map.1,fun {_ φ} hd hc =>
    smap_delta_l I Z hw tx ta mx ma map φ hc hd⟩
  have cards : Ra_cards_d X A j := by
    apply small.cards_of_reflection_l Z
    intro φ ρ η img
    simp only [UnarySchema.denote_iff]
    exact (map.exists_delta_l Z hw tx ta mx ma φ.code.erase φ.code.closed φ.delta0 ρ η img).mpr
  exact ⟨small,cards⟩

/-- 只在秩段内要求初等性，陪域扩大到整个工作站后仍有有界初等性和保基数性。 -/
theoremₛ Smap_d.rank_cards_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (ty : M.TransitiveSet Y) (mx : Smem_d I c X R) (ma : Smem_d I a A S)
    (map : Smap_d I ω c a X A j) (ay : M.mem A Y) (rank : Vr_d Y α A)
    (lim : M.IsLimitOrdinal α) :
    Ra_delta_map_d k X Y j ∧ Ra_cards_d X Y j := by
  have ta := rank.transitive_l ty ay
  haveₛ⟨small,cards⟩ := Smap_d.pure_cards_l Z hw tx ta mx ma map
  exact ⟨⟨⟨map.1.1.mono_target_l I (ty _ ay),map.1.2⟩,small.delta⟩,
    fun _ _ xy card => (cards xy card).rank_l Z ty ay rank lim⟩

end YesMetaZFC.SetTheory.InnerModel
