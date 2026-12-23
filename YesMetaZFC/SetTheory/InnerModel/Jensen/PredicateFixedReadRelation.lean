import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSequenceQueryTwoEntries
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedFrame
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedProjection

/-! # 在同一理论表中读取二元关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i x y a b r A V n z t h D p u v w α : M.Domain}
variable {χ B T ρ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include Z hw oa lx hs
variable {Φ : M.Domain → M.Domain → Prop}
    (px : M.mem p X) (test : Rz_gate_d hs ω p D ρ (n := 2) (fun v => Φ (v 0) (v 1)))
include px test

/-- 编译出同一个条目 z。给它的默认参数依次装入 x、y 和 p，
只需读一位就能询问 Φ x y。 -/
theoremₛ Rz_gate_d.question_l (low : M.MemberSubset ρ X) (wa : M.MemberSubset ω a)
    (ax : M.MemberSubset a X) :
    ∃ z, M.mem z X ∧ ∀ {x y u v}, M.mem x X → M.mem y X → M.mem u X → M.mem v X →
      Rz_frame_d y p u → Rz_frame_d x u v → (Rz_bit_d k ω c X D ρ a v z ↔ Φ x y) := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  haveₛ⟨φ,⟨P,Px,fin,sub,χ,form,read⟩,query⟩ := test
  haveₛ⟨Ψ,pure,unpack⟩ := rz_double_frame_l Z hs tr form
  haveₛ⟨t,tx,_,col⟩ := rz_column_l Z hw oa lx hs Px fin sub (Φ := Ψ) pure p
  haveₛ⟨o,_,ow⟩ := hw.1.1
  haveₛ⟨z,zx,tag⟩ := cl.pair_l k (ax _ (wa _ ow)) tx
  refine ⟨z,zx,?_⟩
  intro x y u v xx yx ux vx yp xu
  let r : Fin 2 → M.Domain := fun i => [x,y].get i
  have inside : ∀ i, M.mem (r i) X := by rowₛ
  have law {w b} (wx : M.mem w X) (bx : M.mem b X) (vw : KPair_d M b v w) :
      Ra_mc_row_d k ω c X a b z ↔ φ (Fin.cases w r) := by
    refine (col wa ax bx (wa _ ow) tag).trans
      ((unpack xx yx px wx ux vx yp xu vw o P).trans
        (Iff.trans (iff_of_eq (congrArg χ ?_)) (read _ (Fin.cases wx inside)).symm))
    rowₛ
  refine Iff.trans ?_ (query r inside).symm
  constructor
  · rintro ⟨w,wx,input,b,bx,vw,hit⟩
    exact ⟨w,input,(law wx bx vw).mp hit⟩
  rintro ⟨w,input,hit⟩
  have wx := input.mem_l Z cl low
  haveₛ⟨b,bx,vw⟩ := cl.pair_l k vx wx
  exact ⟨w,wx,input,b,bx,vw,(law wx bx vw).mpr hit⟩

/-- 只要小界理论 T 在载体内，全部合法条目间仅用 p 的同级二元关系
也能在载体内分离。对实参高度不另取后继。 -/
theoremₛ Rz_gate_d.relation_l (layer : Rg_level_d k ω c X θ n D ρ)
    (ar : M.mem a ρ) (wa : M.MemberSubset ω a) (tx : M.mem T X)
    (tab : Rth_positive_d k ω c X D ρ a p T) :
    ∃ C, M.mem C X ∧ ∀ x y, Rth_scope_d ω a x → Rth_scope_d ω a y → (Rd_entry_d x y C ↔ Φ x y) := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  haveₛ⟨_,_,_,lb,lu,hu,ux⟩ := layer.initial
  have low : M.MemberSubset ρ X := fun _ h => ux _ ((hu _).mp h).1
  haveₛ⟨au,ord⟩ := (hu _).mp ar
  haveₛ⟨i,ib,V,lv,av⟩ := (ja_limit_l K lb lu _).mp au
  have vx := ux _ (ja_value_mem_l K ib lv lu)
  have ax := ux _ au
  haveₛ⟨z,zx,read⟩ := test.question_l Z hw oa lx hs px low wa (tr _ ax)
  haveₛ⟨C,cx,law⟩ := tab.pair_query_l Z hw oa lx hs (lb.1.mem ib) lv vx ord av wa
    (low _ layer.wide) low px tx z zx
  refine ⟨C,cx,fun x y xok yok => ?_⟩
  have xx := xok.mem_l Z hw tr cl ax
  have yx := yok.mem_l Z hw tr cl ax
  haveₛ⟨u,uX,yp⟩ := yok.frame_l Z tr cl ax wa px yx
  haveₛ⟨v,vX,xu⟩ := xok.frame_l Z tr cl ax wa uX xx
  exact (law x y u v xok yok uX vX yp xu).trans (read xx yx uX vX yp xu)

end YesMetaZFC.SetTheory.InnerModel
