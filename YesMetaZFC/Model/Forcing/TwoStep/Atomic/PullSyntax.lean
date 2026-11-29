import YesMetaZFC.Model.Forcing.TwoStep.Atomic.Syntax
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 反向二步等号传输的内部双模拟谓词

条件的首坐标迫使其第二坐标下的名称等号。把两个等号方向同时纳入关系，
其对称性成为直接的见证交换；后续证明再把此谓词分离为实际集合。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} in
set_predicate Curry_pull_d[M] / curry_pull_m (B R z A T C c x y) in M :=
  ⟪∃ p s u v, kpair_sat_l(c, p, s) ∧ curry_sat_l(B, C, x, u) ∧ curry_sat_l(B, C, y, v) ∧
    (iter_eq_sat_l(B, R, z, A, T, p, s, u, v) ∨ iter_eq_sat_l(B, R, z, A, T, p, s, v, u))⟫


theorem curry_pull_symm_l {M : SetTheory.Structure.{u}} {B R z A T C c x y}
    (h : Curry_pull_d M B R z A T C c x y) : Curry_pull_d M B R z A T C c y x := by
  obtain ⟨p, s, u, v, hc, hu, hv, he⟩ := h
  exact ⟨p, s, v, u, hc, hv, hu, he.symm⟩

variable {M : SetTheory.Structure.{u}} in
set_predicate Curry_pull_wit_d[M] / curry_pull_wit_m (B R z A T C S q a y) in M :=
  ⟪∃ r e f, below_sat_l(C, S, C, r, q) ∧ entry_sat_l(e, f, y) ∧ entry_sat_l(r, f, S) ∧
    curry_pull_sat_l(B, R, z, A, T, C, r, a, e)⟫


end YesMetaZFC.Model.Forcing.Internal
