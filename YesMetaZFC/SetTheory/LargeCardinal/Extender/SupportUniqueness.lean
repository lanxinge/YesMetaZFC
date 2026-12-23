import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.ZCut
import YesMetaZFC.SetTheory.InnerModel.Recursion.RangeRigidity

/-! # 截点的传递短商与索引唯一性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d f g i x y a b V t h u v w α β B s U : M.Domain}
variable {i' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 指定的支撑段给出唯一的传递短商。判定依据是两个因子图在全商中
具有同一值域，而不是名字或原始商的编码方式。 -/
theoremₛ Eg_cut_d.unique_l (left : Eg_cut_d k ω X Y j d v U i f)
    (right : Eg_cut_d k ω X Y j d v V i' g) :
    U = V ∧ i = i' ∧ f = g := by
  have same y := (left.range y).trans (right.range y).symm
  have mem {B h x y a b} (map : Ra_delta_map_d k B Y h)
      (xa : Rd_entry_d x a h) (yb : Rd_entry_d y b h) : M.mem x y ↔ M.mem a b := by
    transferₛ via map.delta using [xa,yb] reading Formula.satisfies_mem_iff
  obtain ⟨rfl,rfl⟩ := Fn0_d.range_rigidity_l k left.target right.target
    (fn0_of_function_l k left.next.inject.1) (fn0_of_function_l k right.next.inject.1)
    (fun {_ _ _ _} => mem left.next) (fun {_ _ _ _} => mem right.next) same
  have li := fn0_of_function_l k left.first.inject.1
  have ri := fn0_of_function_l k right.first.inject.1
  have ff := fn0_of_function_l k left.next.inject.1
  refine ⟨rfl,li.ext_l Z.1 ri fun x xx => ?_,rfl⟩
  haveₛ⟨u,uu,xu⟩ := li.2.1 x xx
  haveₛ⟨w,_,xw⟩ := ri.2.1 x xx
  haveₛ⟨y,_,uy⟩ := ff.2.1 u uu
  have wy := (right.comp.value_l ri ff xw).mp ((left.comp.value_l li ff xu).mpr uy)
  exact ⟨u,xu,left.next.inject.2 _ _ _ wy uy ▸ xw⟩

/-- 两次独立计算同一截点的后继索引，所得序数相同。 -/
theoremₛ Eg_cut_index_d.unique_l (left : Eg_cut_index_d k ω X Y j d v α)
    (right : Eg_cut_index_d k ω X Y j d v β) : α = β := by
  haveₛ⟨_,_,_,s,va,ca,sa⟩ := left
  haveₛ⟨_,_,_,t,vb,cb,sb⟩ := right
  obtain ⟨rfl,rfl,rfl⟩ := s.unique_l Z t
  rcases KP.ordinal_trichotomy_l k ca.2.1 cb.2.1 with eq | ab | ba
  · exact eq
  · exact (ca.2.2 _ va (sb _ ab)).elim
  exact (cb.2.2 _ vb (sa _ ba)).elim

end YesMetaZFC.SetTheory.LargeCardinal
