import YesMetaZFC.SetTheory.Pmax.Condition.HistoryIterability
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationDescentCheck

/-! # 普通可迭代性的实际分离公式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate_rule co_iterable_wf_rel := wf_rel_sat_l

/-- 量化同一原历史、原滤子表和原末行，逐行检查集合论内部良基性。 -/
set_predicate Co_iterable0_d / co_iterable0_m (ω Ω z c κ J) in M using Z, I, Z.1 :=
  ⟪∀ α T N G H,
    (∀ i ∈ α, Formula.satisfies_extensionalEq_iff_eq(i,Ω) ∨ i ∈ Ω) →
    it_diagram_sat_l(ω,α,T,N,G) → (∀ j ∈ α, ∀ i ∈ j, rd_entry0_sat_l(i,j,T)) →
    rd_entry0_sat_l(z,c,N) → Il_input_successors_d(ω,α,N,G,z,κ,J,H) → Il_input_limits_d(α,N,G) →
    ∀ i b X R, rd_entry0_sat_l(i,b,N) → Smdl_d(b,X,R) → co_iterable_wf_rel(X,R)⟫

/-- 良基背景中，一阶分离公式与条件记录中的普通可迭代性等价。 -/
theorem co_iterable0_iff_l (wf : WellFounded M.mem) {ω Ω z c κ J : M.Domain} :
    Co_iterable0_d Z ω Ω z c κ J ↔ Co_iterable_d Z ω Ω z c κ J := by
  constructor
  · intro h α T N G H bound diag linear root steps limits i b X R ib dst
    exact il_relation_external_wf_l Z wf
      (h α T N G H bound diag (fun j hj i hi => linear i j hj hi) root steps limits i b X R ib dst)
  · intro h α T N G H bound diag linear root steps limits i b X R ib dst
    exact co_internal_wf_l Z dst
      (h α T N G H bound diag (fun i j hj hi => linear j hj i hi) root steps limits i b X R ib dst)

/-- 分离直接使用原迭代语义的参数，无需额外迭代见证。 -/
theorem co_iterable_sat_l (wf : WellFounded M.mem) {n} (ρ : Env M n) (ω Ω z c κ J : Term n) :
    Formula.satisfies ρ (co_iterable0_m ω Ω z c κ J) ↔
      Co_iterable_d Z (ω.eval ρ) (Ω.eval ρ) (z.eval ρ) (c.eval ρ) (κ.eval ρ) (J.eval ρ) :=
  (co_iterable0_sat_l Z (ZF.modelsKP Z) ρ ..).trans (co_iterable0_iff_l Z wf)

end YesMetaZFC.SetTheory.Pmax
