import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelValues

/-! # 函数图移位与定义的选择无关
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j f g i x y a b A t h F u v m B G : M.Domain}
variable {K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}
include Z lang

/-- 两种定义只要在源上定义同一张全函数图，在任何共同的新输入域上也给出相同的函数。 -/
theoremₛ Rj_trace_d.unique_l (trace : Rj_trace_d sx sy j g h a b)
    (ab : Rd_entry_d a b j) (cb : M.MemberSubset C b) (fn : Fn0_d a X f)
    (left : Rj_graph_d sx sy j g h C f u) (right : Rj_graph_d sx sy j g h C f v)
    (fu : Fn0_d C Y u) (fv : Fn0_d C Y v) : u = v := by
  haveₛ⟨F,first,read⟩ := left
  haveₛ⟨G,second,more⟩ := right
  have pair := (first.and_l Z lang second).rename_l (fun i => ([1,0] : List (Fin 2)).get i)
  have same := trace (fun x => ∃ y, M.mem y X ∧ Rd_entry_d x y f ∧ Rd_entry_d x y f)
    (fun x => ∃ y, M.mem y Y ∧ F x y ∧ G x y) _ _ ab pair.ex_l (fun x xa => by
      haveₛ⟨y,yx,xy⟩ := fn.2.1 x xa
      exact ⟨fun _ => ⟨y,yx,xy,xy⟩,fun _ => xa⟩)
  refine fu.ext_l Z.1 fv fun t tc => ?_
  haveₛ⟨y,yy,fy,gy⟩ := (same _ (cb _ tc)).mp (cb _ tc)
  exact ⟨y,(read _ tc _ yy).mpr fy,(more _ tc _ yy).mpr gy⟩

/-- 属于源的函数图可以直接取像，随后限制输入。 -/
theoremₛ Rj_lang_d.restrict_l (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (fu : Rd_entry_d f u j) (read : ∀ t, M.mem t C → ∀ y, M.mem y Y →
      (Rd_entry_d t y v ↔ Rd_entry_d t y u)) : Rj_graph_d sx sy j g h C f v := by
  have edge : Rj_form_d sx sy (l := 3) (fun v => Rd_entry_d (v 1) (v 2) (v 0))
      (fun v => Rd_entry_d (v 1) (v 2) (v 0)) :=
    rj_delta_l Z sx sy lang.tx lang.ty (set! (f x i) ⟪⌜rd_entry0_m⌝ₚ(x,i,f)⟫)
      (rd_entry0_delta_l ..) (by closedₛ) (fun _ => rd_entry0_sat_l Z.1 ..)
  exact ⟨fun t y => Rd_entry_d t y u,(edge.bind_l fu).raise_l lang.ix lang.iy,read⟩

end YesMetaZFC.SetTheory.InnerModel
