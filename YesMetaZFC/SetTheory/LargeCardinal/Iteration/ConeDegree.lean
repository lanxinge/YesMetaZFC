import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ConeArguments
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRankCardinal
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Padding

/-! # 零次极限上的有界初等性与内基数 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S d f P i x a b r h H u α B Q : M.Domain}
variable {T W G ρ π O z v y n w η μ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (diag : It_diagram_d I ω α T O G) (branch : It_branch_d α T B)
    (cone : It_cone_d I ω B O G c Y S H) (out : It_realizer_d Z B O G W Q P)
    (map : It_factor_d k H P Y W π)
include Z diag branch cone out map
variable (hw : M.IsOmega ω)
    (models : ∀ i d, M.mem i B → Rd_entry_d i d O → It_mem_d I d)
    (my : Smem_d I c Y S) (ty : M.TransitiveSet Y)
include hw models my ty

omit map in
theoremₛ It_cone_d.station_l (fi : Rd_entry_d i f H) (hi : Rd_entry_d i h P) :
    ∃ d X R, Rd_entry_d i d O ∧ Smem_d I d X R ∧ M.TransitiveSet X ∧
      Ra_delta_map_d k X Y f ∧ Ra_cards_d X Y f ∧ M.IsSetFunctionFromTo I h X W := by
  have ib := (cone.domain _).mpr ⟨_,fi⟩
  haveₛ⟨d,ic⟩ := (diag.model_domain _).mp (branch.subset _ ib)
  haveₛ⟨X,R,mx,tx⟩ := models _ _ ib ic
  haveₛ⟨delta,cards⟩ := Smap_d.pure_cards_l Z hw tx ty mx my (cone.elementary _ _ _ _ _ fi ic mx.1)
  exact ⟨d,X,R,ic,mx,tx,delta,cards,fn0_function_l k (out.maps _ _ _ _ _ hi ic mx.1).1⟩

/-- 零次只需按有限元数取共同代表。目标的每个站间复合图有界初等，
当且仅当极限上的因子有界初等。 -/
theoremₛ It_factor_d.bounded_iff_l :
    Ra_delta_map_d k Y W π ↔
      ∀ ⦃i h d X R⦄, Rd_entry_d i h P → Rd_entry_d i d O → Smem_d I d X R → Ra_delta_map_d k X W h := by
  constructor
  · intro low i h d X R hi ic mx
    haveₛ⟨f,fi⟩ := (cone.domain _).mp ((out.domain _).mpr ⟨_,hi⟩)
    haveₛ⟨_,_,_,ic',mx',_,leg,_,fn⟩ := cone.station_l Z diag branch out hw models my ty fi hi
    obtain rfl := diag.model_function.2 _ _ _ ic ic'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx.1 mx'.1
    refine ⟨⟨fn,?_⟩,?_⟩
    · intro a b u au bu
      haveₛ⟨y,_,ay⟩ := leg.inject.1.2.2 _ (fn.input_mem_of_pairMember au)
      haveₛ⟨z,_,bz⟩ := leg.inject.1.2.2 _ (fn.input_mem_of_pairMember bu)
      have eq := low.inject.2 _ _ _ (map.commute fi hi ay au) (map.commute fi hi bz bu)
      exact leg.inject.2 _ _ _ ay (eq.symm ▸ bz)
    intro n φ hd hc ρ η val
    haveₛ⟨v,row⟩ := ew_tuple_l fun a => leg.inject.1.2.2 _ (fn.input_mem_of_pairMember (val a))
    let μ : Env M n := ⟨v,fun _ => Y⟩
    exact (leg.delta hd hc ρ μ (fun a => (row a).2)).trans
      (low.delta hd hc μ η fun a => map.commute fi hi (row a).2 (val a))
  intro low
  refine ⟨⟨map.graph,?_⟩,?_⟩
  · intro a b w aw bw
    haveₛ⟨i,f,h,fi,hi,x,xv,xw⟩ := map.tuple_l Z diag branch cone out
      (n := 2) (v := fun r => [a,b].get r) (w := fun _ => w) (by rowₛ)
    haveₛ⟨_,_,_,ic,mx,_,leg,_⟩ := cone.station_l Z diag branch out hw models my ty fi hi
    have eq := (low hi ic mx).inject.2 _ _ _ (xw 0) (xw 1)
    have first : Rd_entry_d (x 0) a f := xv 0
    exact leg.inject.1.1.2 _ _ _ (eq ▸ first) (xv 1)
  intro n φ hd hc ρ η val
  haveₛ⟨i,f,h,fi,hi,x,xv,xw⟩ := map.tuple_l Z diag branch cone out (v := ρ.bound) (w := η.bound) val
  haveₛ⟨_,X,_,ic,mx,_,leg,_⟩ := cone.station_l Z diag branch out hw models my ty fi hi
  let μ : Env M n := ⟨x,fun _ => X⟩
  exact (leg.delta hd hc μ ρ xv).symm.trans ((low hi ic mx).delta hd hc μ η xw)

/-- 内基数在投影两侧绝对，因而无需在极限上另行假设可接受性。 -/
theoremₛ It_factor_d.cards_iff_l :
    Ra_cards_d Y W π ↔
      ∀ ⦃i h d X R⦄, Rd_entry_d i h P → Rd_entry_d i d O → Smem_d I d X R → Ra_cards_d X W h := by
  constructor
  · intro keep i h d X R hi ic mx x w xw card
    haveₛ⟨f,fi⟩ := (cone.domain _).mp ((out.domain _).mpr ⟨_,hi⟩)
    haveₛ⟨_,_,_,ic',mx',_,leg,cards,fn⟩ := cone.station_l Z diag branch out hw models my ty fi hi
    obtain rfl := diag.model_function.2 _ _ _ ic ic'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx.1 mx'.1
    haveₛ⟨y,_,xy⟩ := leg.inject.1.2.2 _ card.1
    exact keep (map.commute fi hi xy xw) (cards xy card)
  intro keep y w yw card
  haveₛ⟨i,f,x,fi,xy⟩ := cone.cover _ card.1
  haveₛ⟨h,hi⟩ := (out.domain _).mp ((cone.domain _).mpr ⟨_,fi⟩)
  haveₛ⟨_,_,_,ic,mx,tx,leg,_⟩ := cone.station_l Z diag branch out hw models my ty fi hi
  exact keep hi ic mx (map.back_l Z diag branch cone out fi hi xy yw) (leg.reflect_card_l Z tx xy card)

end YesMetaZFC.SetTheory.LargeCardinal
