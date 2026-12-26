import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelCompilation

/-! # 共同内部程序的解释与低输入集合
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f f' i x y a r A n z D F q p : M.Domain}
variable {u v w η m B s W W' σ θ K C l : M.Domain}

variable (l : M.Models KP) in
/-- 低级实参从实际集合 W 中选，同时允许对内部长度的程序量化。 -/
set_predicate Rj_answer_d / rj_answer_m (ω c X W a i s p x y) in M using l :=
  ⟪∃ w ∈ W, Rj_cell_d(ω,c,X,a,i,s,p,w,x,y)⟫

variable (l : M.Models KP) in
/-- 同一内部程序对两边的函数图都给出精确判定。 -/
set_predicate Rji_graph_d / rji_graph_m (ω c X W e Y W' j C f f') in M using l,(kp_pair_l l),l.1 :=
  ⟪∃ a n F r, ∃ i ∈ ω, ∃ s p q, Ss1_formula_d(ω,a,n,F,r) ∧
    rd_entry0_sat_l(s,s,j) ∧ rd_entry0_sat_l(p,q,j) ∧
    (∀ x ∈ X, ∀ y ∈ X, rd_entry0_sat_l(x,y,f) ↔ Rj_answer_d(ω,c,X,W,a,i,s,p,x,y)) ∧
    ∀ x ∈ C, ∀ y ∈ Y, rd_entry0_sat_l(x,y,f') ↔ Rj_answer_d(ω,e,Y,W',a,i,s,q,x,y)⟫

def Rj_args_d (X : M.Domain) (g : Ru_kind M) (W : M.Domain) : Prop :=
  ∀ w, M.mem w W ↔ Rj_arg_d X g w

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rj_args_l {g : Ru_kind M} (mem : ∀ w, Rj_arg_d X g w → M.mem w X) :
    ∃ W, Rj_args_d X g W := by
  cases g with
  | one => exact ⟨X,fun _ => Iff.rfl⟩
  | step θ m D σ =>
    obtainₛ W,read := ⟪w ∈ X | Rg_input_d(X,D,σ,w)⟫
    exact ⟨W,fun w => (read w).trans (and_iff_right_of_imp (mem w))⟩

/-- 固定解释式在两个模型中读同一套指令。 -/
theoremₛ rj_parallel_eval_l (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) :
    Rj_form_d sx sy (l := 7)
      (fun v => ∃ z, M.mem z X ∧ ∃ u, M.mem u X ∧
        (Se_quad_d z (v 3) (v 4) (v 5) (v 6) ∧ KPair_d M u (v 5) z) ∧
         Rs_run_d sx (v 5) u (v 0) (v 1) (v 2))
      (fun v => ∃ z, M.mem z Y ∧ ∃ u, M.mem u Y ∧
        (Se_quad_d z (v 3) (v 4) (v 5) (v 6) ∧ KPair_d M u (v 5) z) ∧
         Rs_run_d sy (v 5) u (v 0) (v 1) (v 2)) := by
  let Φ := fun v : Fin 9 → M.Domain =>
    Se_quad_d (v 1) (v 5) (v 6) (v 7) (v 8) ∧ KPair_d M (v 0) (v 7) (v 1)
  have tag : Rj_form_d sx sy Φ Φ :=
    rj_delta_l Z sx sy tx ty (set! (u z _ _ _ p w x y) ⟪⌜se_quad_m⌝ₚ(z,p,w,x,y) ∧ ⌜kpair0_m⌝ₚ(u,x,z)⟫)
      (.conj (se_quad_delta_l ..) (kpair0_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (se_quad_sat_l Z.1 ..) (kpair0_sat_l Z.1 ..)))
  have run : Rj_form_d sx sy (l := 5)
      (fun v => Rs_run_d sx (v 0) (v 1) (v 2) (v 3) (v 4))
      (fun v => Rs_run_d sy (v 0) (v 1) (v 2) (v 3) (v 4)) := by
    refine ⟨pr_swt_m,pr_swt_sigma1_l,pr_swt_closed_l,fun η =>
      (rs_sat_iff_l sx pr_swt_closed_l η).symm.trans (iff_of_eq ?_),fun η =>
      (rs_sat_iff_l sy pr_swt_closed_l η).symm.trans (iff_of_eq ?_)⟩
    all_goals
      unfold Rs_run_d
      apply congrArg
      rowₛ
  exact (tag.and_l (run.rename_l (fun i => ([7,0,2,3,4] : List (Fin 9)).get i))).ex_l.ex_l

end YesMetaZFC.SetTheory.InnerModel
