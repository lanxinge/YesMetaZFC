import YesMetaZFC.Logic.Arithmetic.ACA0.Tree
import YesMetaZFC.Model.Arithmetic.Z2.Beta
import YesMetaZFC.Model.Arithmetic.PA.Walk

/-! # 二叉树公式在任意双排序结构中的语义

有限步行直接使用原数域的 β 历史。步进公式可以读取混合自由参数，
其余绑定变量只用于位置和节点。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Tree
open Logic FirstOrder Logic.Arithmetic.ACA0.Tree
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {𝒩 : Structure.{0,0,0,u} τ} {Γ Δ : SortContext τ}
local_alias "D" => Z2.num_l 𝒩
local_alias "M" => Z2.reduct_m 𝒩

theorem walk_sat_m (E : Step_m Δ) (R : Assignment 𝒩 Δ → D → D → D → Prop)
    (hE : ∀ {A} (η : Env 𝒩 A Δ) (i a d : Num_m A Δ),
      (E i a d).satisfies η ↔ R η.freeVal (i.eval η) (a.eval η) (d.eval η))
    (η : Env 𝒩 Γ Δ) (x n y : Num_m Γ Δ) :
    (walk_m E x n y).satisfies η ↔ PA.Walk.walk_l (ℳ := M) (R η.freeVal) (x.eval η) (n.eval η) (y.eval η) := by
  simp only [walk_m, steps_m, transition_m, PA.Walk.walk_l, PA.History.graph_l, Formula.satisfies,
    Z2.Beta.graph_sat_m, Z2.lt_sat_m, hE, exists_eq_left, Term.eval_weakenBound]
  rfl

noncomputable def root_l (𝒩 : Structure.{0,0,0,u} τ) : Z2.num_l 𝒩 := Z2.succ_l (Z2.zero_l 𝒩)
noncomputable def left_l (a : D) : D := add_l (ℳ := M) a a
noncomputable def right_l (a : D) : D := Z2.succ_l (left_l a)

noncomputable def Edge_d (T : Z2.set_l 𝒩) (a d : D) : Prop := Z2.mem_l d T ∧ (d = left_l a ∨ d = right_l a)

noncomputable def Inf_d (T : Z2.set_l 𝒩) (a : D) : Prop :=
  Z2.mem_l a T ∧ ∀ n, ∃ y, PA.Walk.walk_l (ℳ := M) (fun _ => Edge_d T) a n y

noncomputable def Choose_d (T : Z2.set_l 𝒩) (_ a d : D) : Prop :=
  Z2.mem_l d T ∧ ((Inf_d T (left_l a) ∧ d = left_l a) ∨ (¬ Inf_d T (left_l a) ∧ d = right_l a))

noncomputable def BitStep_d (T B : Z2.set_l 𝒩) (i a d : D) : Prop :=
  Z2.mem_l d T ∧ ((¬ Z2.mem_l i B ∧ d = left_l a) ∨ (Z2.mem_l i B ∧ d = right_l a))

noncomputable def Path_d (T B : Z2.set_l 𝒩) : Prop :=
  Z2.mem_l (root_l 𝒩) T ∧ ∀ n, ∃ y, PA.Walk.walk_l (ℳ := M) (BitStep_d T B) (root_l 𝒩) n y

theorem infinite_sat_m (T : Variable Δ S) (η : Env 𝒩 Γ Δ) (x : Num_m Γ Δ) :
    (infinite_m T x).satisfies η ↔ Inf_d (η.freeVal T) (x.eval η) := by
  simp only [infinite_m, Formula.satisfies, Inf_d,
    walk_sat_m (𝒩 := 𝒩) (edge_m T) (fun v _ => Edge_d (v T)) (fun _ _ _ _ => by rfl),
    Term.eval_weakenBound]
  rfl

theorem choose_walk_sat_m (T : Variable Δ S) (η : Env 𝒩 Γ Δ) (x n y : Num_m Γ Δ) :
    (walk_m (choose_m T) x n y).satisfies η ↔
      PA.Walk.walk_l (ℳ := M) (Choose_d (η.freeVal T)) (x.eval η) (n.eval η) (y.eval η) := by
  apply walk_sat_m (choose_m T) (fun v => Choose_d (v T))
  intro A a i t d
  simp only [choose_m, Formula.satisfies, infinite_sat_m, Choose_d]
  rfl

theorem path_sat_m (T B : Variable Δ S) (η : Env 𝒩 [] Δ) :
    (path_m T B).satisfies η ↔ Path_d (η.freeVal T) (η.freeVal B) := by
  simp only [path_m, Formula.satisfies, Path_d,
    walk_sat_m (𝒩 := 𝒩) (bit_step_m T B) (fun v => BitStep_d (v T) (v B)) (fun _ _ _ _ => by rfl)]
  rfl

theorem wkl_iff_m : wkl_m.TrueIn 𝒩 ↔
    ∀ T : Z2.set_l 𝒩, Inf_d T (root_l 𝒩) → ∃ B : Z2.set_l 𝒩, Path_d T B := by
  rw [Formula.TrueIn, wkl_m, Formula.satisfies_forallFreeTop]
  apply forall_congr'
  intro T
  simp only [Formula.satisfies, infinite_sat_m, Formula.satisfies_existsFreeTop, path_sat_m]
  rfl

end YesMetaZFC.Model.Arithmetic.ACA0.Tree
