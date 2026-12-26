import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ConeDegree
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyColumns

/-! # 复合目标投影的消去 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X Y j g x a b r h W ρ z v y n w η μ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (leg : Ra_delta_map_d k Y W g) (fn : Fn0_d X Y j)
    (comp : ∀ x w, Rd_entry_d x w h ↔ ∃ y, Rd_entry_d x y j ∧ Rd_entry_d y w g)
include Z leg fn comp

/-- 目标投影有界初等时，和投影复合不改变有界初等性。 -/
theoremₛ ra_delta_post_l (rel : M.IsSetRelation I h) :
    Ra_delta_map_d k X Y j ↔ Ra_delta_map_d k X W h := by
  have right := fn0_of_function_l k leg.inject.1
  haveₛ⟨r,cp⟩ := cp0_exists_l k fn right
  have eq := (fn0_function_l k cp.1).1.1.eq_of_pairMember_iff Z.1 rel fun x w =>
    (cp.entry_l fn right).trans (comp x w).symm
  subst r
  constructor
  · intro top
    refine ⟨⟨fn0_function_l k cp.1,?_⟩,?_⟩
    · intro a b z az bz
      haveₛ⟨x,ax,xz⟩ := (comp _ _).mp az
      haveₛ⟨y,by',yz⟩ := (comp _ _).mp bz
      obtain rfl := leg.inject.2 _ _ _ xz yz
      exact top.inject.2 _ _ _ ax by'
    intro n φ hd hc ρ η val
    haveₛ⟨v,row⟩ := ew_tuple_l fun a => (comp _ _).mp (val a)
    let μ : Env M n := ⟨v,fun _ => Y⟩
    exact (top.delta hd hc ρ μ (fun a => (row a).1)).trans (leg.delta hd hc μ η fun a => (row a).2)
  intro low
  refine ⟨⟨fn0_function_l k fn,?_⟩,?_⟩
  · intro a b y ay by'
    haveₛ⟨w,_,yw⟩ := right.2.1 _ (fn.bound_l ay).2
    exact low.inject.2 _ _ _ ((comp _ _).mpr ⟨_,ay,yw⟩) ((comp _ _).mpr ⟨_,by',yw⟩)
  intro n φ hd hc ρ η val
  haveₛ⟨v,row⟩ := ew_tuple_l fun a => right.2.1 _ (fn.bound_l (val a)).2
  let μ : Env M n := ⟨v,fun _ => W⟩
  exact (low.delta hd hc ρ μ fun a => (comp _ _).mpr ⟨_,val a,(row a).2⟩).trans
    (leg.delta hd hc η μ fun a => (row a).2).symm

theoremₛ ra_cards_post_l (ty : M.TransitiveSet Y) (keep : Ra_cards_d Y W g) :
    Ra_cards_d X Y j ↔ Ra_cards_d X W h := by
  constructor
  · intro high x w xw card
    haveₛ⟨y,xy,yw⟩ := (comp _ _).mp xw
    exact keep yw (high xy card)
  intro low x y xy card
  haveₛ⟨w,_,yw⟩ := leg.inject.1.2.2 _ (fn.bound_l xy).2
  exact leg.reflect_card_l Z ty yw (low ((comp _ _).mpr ⟨y,xy,yw⟩) card)

end YesMetaZFC.SetTheory.LargeCardinal
