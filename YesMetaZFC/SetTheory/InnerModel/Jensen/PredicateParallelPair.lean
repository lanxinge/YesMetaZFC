import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelParameters
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 带参公式的共同合取
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j g i x y a b r A V t h F q p u v : M.Domain}
variable {w m B s U G K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cx : Rd_closed_d X)
    (map : Ra_delta_map_d k X Y j)
include Z

include cx map in
/-- 参数配对也随图移动，只需源对有序对封闭。 -/
theoremₛ Ra_delta_map_d.pair_l (pq : Rd_entry_d p q j) (rs : Rd_entry_d r s j)
    (tag : KPair_d M a p r) : ∃ b, Rd_entry_d a b j ∧ KPair_d M b q s := by
  chaseₛ [map.inject] as px : M.mem p X
  chaseₛ [map.inject] as rx : M.mem r X
  have ax := cx .opair p r p px rx px a (rd_opair_value_l Z.1 tag)
  chaseₛ [map.inject] at a as ⟨b,_,ab⟩
  refine ⟨b,ab,?_⟩
  transferₛ from tag via map.delta using [ab,pq,rs,kpair0_delta_l] reading kpair0_sat_l

include tx ty in
theoremₛ rj_pair_l (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S) :
    Rj_form_d sx sy (l := 3) (fun v => KPair_d M (v 2) (v 0) (v 1))
      (fun v => KPair_d M (v 2) (v 0) (v 1)) :=
  rj_delta_l Z sx sy tx ty (set! (x y p) ⟪⌜kpair0_m⌝ₚ(p,x,y)⟫)
    (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)

include tx ty cx map

/-- 合取时只需把两份参数配成一对，不要求两个程序使用相同参数。 -/
theoremₛ Rj_open_d.and_l (h : Rj_open_d sx sy j Φ Ψ) (g : Rj_open_d sx sy j Φ' Ψ') :
    Rj_open_d sx sy j (fun v => Φ v ∧ Φ' v) (fun v => Ψ v ∧ Ψ' v) := by
  haveₛ⟨p,q,pq,F,G,first,src,dst⟩ := h
  haveₛ⟨r,s,rs,U,V,second,left,right⟩ := g
  haveₛ⟨a,tag⟩ := I.total p r
  haveₛ⟨b,ab,key⟩ := map.pair_l Z cx pq rs tag
  let col (x : Fin (l+3)) : Fin (l+1) → Fin (l+3) := Fin.cases x (fun i => i.succ.succ.succ)
  have eq (x : Fin (l+3)) (u w t : M.Domain) (v : Fin l → M.Domain) :
      (fun i => Fin.cases u (Fin.cases w (Fin.cases t v)) (col x i)) =
        Fin.cases (Fin.cases u (Fin.cases w (Fin.cases t v)) x) v :=
    funext (Fin.cases rfl fun _ => rfl)
  have pair := (rj_pair_l Z tx ty sx sy).rename_l (fun i => ([0,1,2] : List (Fin (l+3))).get i)
  have both := (first.rename_l (col 0)).and_l (second.rename_l (col 1))
  have fn := map.inject.1
  refine ⟨a,b,ab,_,_,(pair.and_l both).ex_l.ex_l,fun v inside => ?_,fun v inside => ?_⟩
  · simp only [src _ inside,left _ inside,eq,Fin.cases_zero]
    refine ⟨fun h => ⟨r,fn.input_mem_of_pairMember rs,p,fn.input_mem_of_pairMember pq,tag,h⟩,?_⟩
    rintro ⟨u,_,w,_,part,hit⟩
    obtain ⟨rfl,rfl⟩ := I.injective tag part
    exact hit
  · simp only [dst _ inside,right _ inside,eq,Fin.cases_zero]
    refine ⟨fun h => ⟨s,fn.output_mem_of_pairMember rs,q,fn.output_mem_of_pairMember pq,key,h⟩,?_⟩
    rintro ⟨u,_,w,_,part,hit⟩
    obtain ⟨rfl,rfl⟩ := I.injective key part
    exact hit

end YesMetaZFC.SetTheory.InnerModel
