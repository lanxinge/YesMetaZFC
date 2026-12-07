import YesMetaZFC.Model.Forcing.TwoStep.Names.Forcing
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 二步名称等号传输的内部归纳公式

归纳结论本身是一条原模型公式：首坐标迫使第二阶段的内部等号力迫。
子名称归纳因此使用原 ZF 的条目归纳，而不要求模型在外部良基。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

noncomputable def iter_eq_body_m : Formula 1 5 := eq_force_m (.bound 4) (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest
@[simp] theorem iter_eq_closed_l : iter_eq_body_m.FreeClosed := eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

noncomputable def iter_eq_env_l {M : SetTheory.Structure.{u}} (A T s u v : M.Domain) : Env M 5 :=
  ((((⟨fun _ => A, fun _ => A⟩ : Env M 1).push T).push s).push u).push v

noncomputable def Iter_eq_d (M : SetTheory.Structure.{u}) (B R z A T p s u v : M.Domain) : Prop :=
  Forces_d M B R z iter_eq_body_m (iter_eq_env_l A T s u v) p

variable {M : SetTheory.Structure.{u}} in
set_predicate Iter_eq_check_d / iter_eq_m (B R z A T p s u v) in M
    using (5 : Nat), iter_eq_body_m, iter_eq_closed_l satisfies iter_eq_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[v,u,s,T,A], B, R, z, p, A)⟫

theorem iter_eq_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n} (ρ : Env M n)
    (B R z A T p s u v : Term n) : Formula.satisfies ρ (iter_eq_m B R z A T p s u v) ↔
      Iter_eq_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (A.eval ρ) (T.eval ρ) (p.eval ρ) (s.eval ρ) (u.eval ρ) (v.eval ρ) := by
  simp only [iter_eq_read_l hE, Iter_eq_check_d, Iter_eq_d]
  apply forces_env_l hE iter_eq_body_m iter_eq_closed_l
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))

variable {M : SetTheory.Structure.{u}} in
set_predicate Curry_eq_d[M] / curry_eq_m (B R z A T C S x) in M :=
  ⟪name_sat_l(C, x) → (∀ y c p s u v, name_sat_l(C, y) ∧ kpair_sat_l(c, p, s) ∧
    eq_force_sat_l(C, S, C, c, x, y) ∧ curry_sat_l(B, C, x, u) ∧ curry_sat_l(B, C, y, v) →
    iter_eq_sat_l(B, R, z, A, T, p, s, u, v))⟫


variable {M : SetTheory.Structure.{u}} in
set_predicate Curry_children_d / curry_children_m (B R z A T C S x) in M :=
  ⟪∀ a c, entry_sat_l(a, c, x) → curry_eq_sat_l(B, R, z, A, T, C, S, a)⟫


end YesMetaZFC.Model.Forcing.Internal
