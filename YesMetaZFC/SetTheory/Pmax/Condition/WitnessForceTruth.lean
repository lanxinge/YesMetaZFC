import YesMetaZFC.SetTheory.Pmax.Condition.WitnessPrepared
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth

/-! # 原小偏序力迫句与同一实际扩张中的 W2 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private def co_w2_matrix_m {n} (ψ : Co_matrix_m 2) (J A x y : Term n) : Formula 1 n :=
  co_matrix_lower_m ψ J A (Fin.cases x (fun _ => y))

@[local simp] private theorem co_w2_matrix_closed_l {n} (ψ : Co_matrix_m 2) (J A x y : Term n)
    (hJ : J.freeSupport = []) (hA : A.freeSupport = []) (hx : x.freeSupport = []) (hy : y.freeSupport = []) :
    (co_w2_matrix_m ψ J A x y).FreeClosed :=
  co_matrix_closed_l ψ J A _ hJ hA (Fin.cases hx fun _ => hy)

private theorem co_w2_matrix_sat_l (hE : Extensional M) {n} (ψ : Co_matrix_m 2) (ρ : Env M n) (J A x y : Term n) :
    Formula.satisfies ρ (co_w2_matrix_m ψ J A x y) ↔
      Co_matrix_truth_d (J.eval ρ) (A.eval ρ) ψ (Fin.cases (x.eval ρ) (fun _ => y.eval ρ)) := by
  refine (co_matrix_sat_l hE ψ ρ J A (Fin.cases x (fun _ => y))).trans ?_
  exact Iff.of_eq (congrArg (Co_matrix_truth_d (J.eval ρ) (A.eval ρ) ψ)
    (funext (Fin.cases rfl fun _ => rfl)))

set_predicate_rule co_w2_matrix := co_w2_matrix_sat_l

variable (K : M.Models KP) (ψ : Co_matrix_m 2) in
/-- W2 的四个固定项是自然数集、坐标积、有限列域和正投影树。 -/
set_predicate Co_w2_d[ψ] / co_w2_m[ψ] (ω Q F T) in M using (kp_pair_l K), K.1 :=
  ⟪∀ ν μ A NS, hartogs_sat_l(ν,ω) → hartogs_sat_l(μ,ν) →
    (∀ x, x ∈ A ↔ Tp_projection_d(ω,ω,Q,F,T,x)) → Ns_ideal_d(ν,NS) →
    ∀ u, Hmem_d(μ,u) → ∃ y, Hmem_d(μ,y) ∧ co_w2_matrix[ψ] (NS,A,u,y)⟫

/-- 真值引理读取同一条实际泛型。原树的四个坐标都取指定基条件的规范名称。 -/
theorem co_w2_forces_l (Z : M.Models ZF) {B R b ω Q F T : M.Domain}
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G) (gb : G b)
    (e : M.Domain → (extension_l M Z B R B G).Domain)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (ψ : Co_matrix_m 2) (t : Fin 4 → M.Domain)
    (names : ∀ i, Check_d M b ([ω,Q,F,T].get i) (t i))
    (forces : Forces_d M B R B (co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ⟨t,fun _ => B⟩ b) :
    Co_w2_d (ZF.modelsKP (preserves_zf_l O Z gen)) ψ (e ω) (e Q) (e F) (e T) := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let K := ZF.modelsKP ZE
  let η : Env E 4 := ⟨fun i => e ([ω,Q,F,T].get i),fun _ => e B⟩
  let φ : Formula 1 4 := co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have closed : φ.FreeClosed := co_w2_m_freeClosed ψ _ _ _ _ rfl rfl rfl rfl
  have vals i : Qval_d M B R B G (t i) (η.bound i) := ec _ _ (names i)
  have sat := (forcing_closed_truth_l Z O gen φ closed ⟨t,fun _ => B⟩ η vals).mp ⟨b,gb,forces⟩
  exact (co_w2_sat_l K ψ η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp sat

end YesMetaZFC.SetTheory.Pmax
