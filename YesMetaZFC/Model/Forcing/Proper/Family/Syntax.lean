import YesMetaZFC.Model.Forcing.Proper.Family.Basic
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 全阶段 H(χ) 提升的内部力迫证书

每个成员阶段、每个主条件及其规范 N[G] 名称都由对象量词约束。
证书正文只含原公式与实际名称力迫，可直接进入内部递归模式。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u

noncomputable def hsub_body_m : Formula 1 4 := hsub_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest
@[simp] theorem hsub_body_closed_l : hsub_body_m.FreeClosed := hsub_m_freeClosed _ _ _ _ rfl rfl rfl rfl

noncomputable def hsub_env_l {M : SetTheory.Structure.{u}} (w v ν μ : M.Domain) : Env M 4 :=
  (((⟨fun _ => w, fun _ => w⟩ : Env M 1).push v).push ν).push μ

noncomputable def hsub_force_m {n} (B R q w v ν μ : Term n) : Formula 1 n :=
  force_at_m hsub_body_m (Fin.cases μ (Fin.cases ν (Fin.cases v (fun _ => w)))) B R B q

@[simp] theorem hsub_force_closed_l {n} (B R q w v ν μ : Term n)
    (hB : B.freeSupport = []) (hR : R.freeSupport = []) (hq : q.freeSupport = [])
    (hw : w.freeSupport = []) (hv : v.freeSupport = []) (hν : ν.freeSupport = []) (hμ : μ.freeSupport = []) :
    (hsub_force_m B R q w v ν μ).FreeClosed :=
  force_at_closed_l _ _ _ _ _ _ hsub_body_closed_l
    (Fin.cases hμ (Fin.cases hν (Fin.cases hv (fun _ => hw)))) hB hR hB hq

theorem hsub_force_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n} (ρ : Env M n)
    (B R q w v ν μ : Term n) : Formula.satisfies ρ (hsub_force_m B R q w v ν μ) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) hsub_body_m
        (hsub_env_l (w.eval ρ) (v.eval ρ) (ν.eval ρ) (μ.eval ρ)) (q.eval ρ) :=
  (force_at_sat_l _ _ _ _ _ _ _).trans (forces_env_l hE _ hsub_body_closed_l _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))) _)

variable {M : SetTheory.Structure.{u}} in
set_predicate Hlift_d[M] / hlift_m (ω δ F G b χ X N w v) in M :=
  ⟪check_sat_l(b, ω, w) ∧ check_sat_l(b, χ, v) ∧ (∀ i B R q ν μ, i ∈ δ → i ∈ N → entry_sat_l(i, B, F) →
    entry_sat_l(i, R, G) → cond_order_sat_l(B, R, B) → b ∈ B → mstr_sat_l(B, R, B, N, q) →
    entry_sat_l(q, b, R) → ng_name_sat_l(B, X, ν) → ng_name_sat_l(B, N, μ) →
    hsub_force_sat_l(B, R, q, w, v, ν, μ))⟫


end YesMetaZFC.Model.Forcing.Internal
