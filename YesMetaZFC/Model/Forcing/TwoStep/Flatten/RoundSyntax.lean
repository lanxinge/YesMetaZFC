import YesMetaZFC.Model.Forcing.TwoStep.Flatten.Construction
import YesMetaZFC.Model.Forcing.TwoStep.Names.Forcing
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 名称摊平后求值还原的内部归纳公式

在首阶段根条件以下，若原名称解释为第二阶段名称，则所有第二阶段条件都
迫使它等于摊平后再转换的名称。该断言保留为原模型内的一条实际力迫公式。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} in
set_predicate Round_body_formula_d / round_body_m (x0 x1 x2 x3) bound in M satisfies round_body_formula_l :=
  ⟪name_sat_l(x3, x1) → (∀ x, x ∈ x3 → eq_force_sat_l(x3, x2, x3, x, x1, x0))⟫

@[simp] theorem round_closed_l : round_body_m.FreeClosed := by
  simp only [round_body_m, Definitional.Formula.FreeClosed]
  exact ⟨name_m_freeClosed _ _ rfl rfl, ⟨rfl, rfl⟩, eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩

def round_env_l {M : SetTheory.Structure.{u}} (A T x t : M.Domain) : Env M 4 :=
  (((⟨fun _ => A, fun _ => A⟩ : Env M 1).push T).push x).push t

def Round_force_d (M : SetTheory.Structure.{u}) (B R z A T p x t : M.Domain) : Prop :=
  Forces_d M B R z round_body_m (round_env_l A T x t) p

variable {M : SetTheory.Structure.{u}} in
set_predicate Round_force_check_d / round_force_m (B R z A T p x t) in M
    using (4 : Nat), round_body_m, round_closed_l satisfies round_force_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[t,x,T,A], B, R, z, p, A)⟫

theorem round_body_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) (ρ : Env M 4) :
    Formula.satisfies ρ round_body_m ↔ (Name_d M (ρ.bound 3) (ρ.bound 1) → ∀ q,
      M.mem q (ρ.bound 3) → Eq_force_d M (ρ.bound 3) (ρ.bound 2) (ρ.bound 3) q (ρ.bound 1) (ρ.bound 0)) := by
  simp only [round_body_m, Formula.satisfies_imp_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_mem_iff, name_sat_l M hE, eq_force_sat_l M hE]
  rfl

theorem round_force_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n} (ρ : Env M n)
    (B R z A T p x t : Term n) : Formula.satisfies ρ (round_force_m B R z A T p x t) ↔
      Round_force_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (A.eval ρ) (T.eval ρ) (p.eval ρ) (x.eval ρ) (t.eval ρ) := by
  simp only [round_force_read_l hE, Round_force_check_d, Round_force_d]
  apply forces_env_l hE round_body_m round_closed_l
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))

variable {M : SetTheory.Structure.{u}} in
set_predicate Flat_round_d[M] / flat_round_m (B R z b A T C x) in M :=
  ⟪name_sat_l(B, x) → (∀ f t p, flat_sat_l(B, R, z, C, x, f) ∧ curry_sat_l(B, C, f, t) ∧
    below_sat_l(B, R, z, p, b) → round_force_sat_l(B, R, z, A, T, p, x, t))⟫


variable {M : SetTheory.Structure.{u}} in
set_predicate Flat_round_children_d / flat_round_children_m (B R z b A T C x) in M :=
  ⟪∀ a, entry_path_sat_l[3] (x, a) → flat_round_sat_l(B, R, z, b, A, T, C, a)⟫


end YesMetaZFC.Model.Forcing.Internal
