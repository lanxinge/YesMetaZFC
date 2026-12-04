import YesMetaZFC.Model.Arithmetic.Pairing
import YesMetaZFC.Logic.Arithmetic.ISigma1.Pairing
import YesMetaZFC.Model.Arithmetic.PA.OrderedOperations

/-! # IΔ₀ 数域中配对覆盖所有模型数

两个反解坐标均不超过待解的数，因此反解存在是有界公式。后继步沿平方层的两个边移动，
跨层时使用已证后继平方恒等式，不对模型数使用宿主递归。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Pairing
open Logic FirstOrder Logic.Arithmetic Model.Arithmetic.Pairing
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}
/-- 两个坐标都不超过图码，估计只使用无量词归纳的半环运算。 -/
theorem coordinates_m (hO : Theory.Models ℳ Logic.Arithmetic.Fragment.qf_m) {m n p : num_l ℳ}
    (hp : graph_l m n p) : le_l m p ∧ le_l n p := by
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨⟨mul_l n n, add_comm_m hO _ _⟩, le_trans_m hO (self_le_square_m hO n) ⟨m, rfl⟩⟩
  · exact ⟨le_trans_m hO (show le_l m (add_l (mul_l m m) m) from ⟨_, add_comm_m hO _ _⟩) ⟨n, rfl⟩,
      ⟨add_l (mul_l m m) m, add_comm_m hO _ _⟩⟩

variable (hD : Theory.Models ℳ Logic.Arithmetic.ISigma1.delta_theory_m)
include hD

theorem successor_m (m n p : num_l ℳ) (hp : graph_l m n p) : ∃ a b, graph_l a b (succ_l p) := by
  classical
  have hQ := Fragment.robinson_m (ISigma1.qf_m hD)
  by_cases h : lt_l m n
  · obtain rfl := (of_lt_m h).mp hp
    by_cases h₁ : lt_l (succ_l m) n
    · refine ⟨succ_l m, n, ?_⟩
      apply (of_lt_m h₁).mpr
      exact Q.add_succ_m hQ _ _
    · have h₂ : succ_l m = n := le_antisymm_m (ISigma1.qf_m hD) h (le_of_not_lt_m hD h₁)
      refine ⟨n, zero_l ℳ, ?_⟩
      rw [of_not_lt_m (not_lt_of_le_m (ISigma1.qf_m hD) (zero_le_m (ISigma1.qf_m hD) n)), Q.add_zero_m hQ]
      exact (congrArg (add_l (mul_l n n)) h₂.symm).trans (Q.add_succ_m hQ _ _)
  · obtain rfl := (of_not_lt_m h).mp hp
    by_cases h₁ : lt_l n m
    · refine ⟨m, succ_l n, ?_⟩
      apply (of_not_lt_m (not_lt_of_le_m (ISigma1.qf_m hD) h₁)).mpr
      exact Q.add_succ_m hQ _ _
    · have h₂ : n = m := le_antisymm_m (ISigma1.qf_m hD) (le_of_not_lt_m hD h) (le_of_not_lt_m hD h₁)
      subst n
      refine ⟨zero_l ℳ, succ_l m, ?_⟩
      have h₃ := (lt_succ_m (ISigma1.qf_m hD)).mpr (zero_le_m (ISigma1.qf_m hD) m)
      rw [of_lt_m h₃, Q.add_zero_m hQ]
      exact square_succ_m (ISigma1.qf_m hD) m

theorem surjective_m (z : num_l ℳ) : ∃ m n, graph_l m n z := by
  let s : OpenTerm signature_m [.num] .num := .fvar .here
  let t : Term signature_m [.num,.num] [.num] .num := .bvar (.there .here)
  let φ := Logic.Arithmetic.ISigma1.ex_lt_m (succ_m s) (Logic.Arithmetic.ISigma1.ex_lt_m (succ_m (s.weakenBound Logic.Arithmetic.sort_m.num))
    (Logic.Arithmetic.Pairing.graph_m t (.bvar .here) (.fvar .here)))
  have bounded : Logic.Arithmetic.ISigma1.Bounded_m φ :=
    Logic.Arithmetic.ISigma1.ex_bounded_m _ (Logic.Arithmetic.ISigma1.ex_bounded_m _ (Logic.Arithmetic.ISigma1.pair_bounded_m _ _ _))
  have hφ (v : num_l ℳ) : φ.satisfies (Env.empty.pushFree v) ↔ ∃ m n, graph_l m n v := by
    simp only [φ, ISigma1.ex_sat_m, graph_sat_m]
    change (∃ a, lt_l a (succ_l v) ∧ ∃ b, lt_l b (succ_l v) ∧ graph_l a b v) ↔ _
    refine ⟨fun ⟨a, _, b, _, hp⟩ => ⟨a,b,hp⟩, ?_⟩
    rintro ⟨a,b,hp⟩
    obtain ⟨ha, hb⟩ := coordinates_m (ISigma1.qf_m hD) hp
    exact ⟨a, (lt_succ_m (ISigma1.qf_m hD)).mpr ha, b, (lt_succ_m (ISigma1.qf_m hD)).mpr hb, hp⟩
  apply Fragment.induct_m hD φ bounded Env.empty (fun v => ∃ m n, graph_l m n v) hφ ?_ ?_ z
  · refine ⟨zero_l ℳ, zero_l ℳ, ?_⟩
    simp only [of_not_lt_m (lt_irrefl_m (ISigma1.qf_m hD) _), Q.mul_zero_m (Fragment.robinson_m (ISigma1.qf_m hD)),
      Q.add_zero_m (Fragment.robinson_m (ISigma1.qf_m hD))]
  · rintro z ⟨m, n, hp⟩
    exact successor_m hD m n z hp

end YesMetaZFC.Model.Arithmetic.PA.Pairing
