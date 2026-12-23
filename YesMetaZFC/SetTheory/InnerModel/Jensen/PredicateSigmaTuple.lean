import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaChoice

/-! # 把有限列实参化为一个默认值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R j i n p v w η m B K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) {m : Nat}
include Z hs tr

/-- 把有限列实参封为一个集合。首槽固定一个元素以统一处理空列。 -/
theoremₛ rs_tuple_l (px : M.mem p X) :
    Rs_def_d hs (n := m+1) (fun v => Rt_tuple_d (Fin.cases p (fun i : Fin m => v i.succ)) (v 0)) := by
  let arg : Fin (m+1) → Term (1+(m+1)) := Fin.cases (.bound ⟨m+1,by omega⟩)
    (fun i => .bound ⟨i.val+1,by omega⟩)
  let η := envₛ[p]
  refine rs_delta_l Z hs (n := m+1) tr η (fun _ => px)
    (rt_tuple0_m arg (.bound 0)) (rt_tuple0_delta_l ..)
    (rt_tuple0_closed_l _ _ (Fin.cases rfl fun _ => rfl) rfl)
    (fun v => (rt_tuple0_sat_l Z.1 ..).trans ?_)
  have eq : (fun i => (arg i).eval (rt_push_d η (m+1) v)) =
      Fin.cases p (fun i : Fin m => v i.succ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact rt_push_old_l η v (0 : Fin 1)
    · exact rt_push_new_l η v j.succ
  rw [eq]
  exact iff_of_eq (congrArg _ (rt_push_new_l η v 0))

theoremₛ Rs_def_d.pack_l (px : M.mem p X) {Φ : (Fin (m+1) → M.Domain) → Prop}
    (test : Rs_def_d hs Φ) :
    Rs_def_d hs (n := 2) (fun v => ∃ w : Fin m → M.Domain,
      (∀ i, M.mem (w i) X) ∧ Rt_tuple_d (Fin.cases p w) (v 1) ∧ Φ (Fin.cases (v 0) w)) := by
  let arg (j : Fin 2) : Fin (m+1) → Fin (2+m) :=
    Fin.cases ⟨m+j.val,by omega⟩ fun i => ⟨i.val,by omega⟩
  have tag := (rs_tuple_l Z hs tr px).reindex_l (arg 1)
  have both := tag.and_l (test.reindex_l (arg 0))
  refine ((rs_closed_l hs).block_l (n := m) (m := 2) both).congr_l fun v _ =>
    exists_congr fun w => and_congr_right fun _ => ?_
  let η : Env M 2 := ⟨v,fun _ => X⟩
  have eq (j : Fin 2) : (fun i => (rt_push_d η m w).bound (arg j i)) =
      Fin.cases (v j) w := funext (Fin.cases (rt_push_old_l η w j) (fun i => rt_push_new_l η w i))
  rw [eq,eq]
  rfl

end YesMetaZFC.SetTheory.InnerModel
