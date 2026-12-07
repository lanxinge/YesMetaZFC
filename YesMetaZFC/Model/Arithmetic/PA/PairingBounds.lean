import YesMetaZFC.Model.Arithmetic.Pairing
import YesMetaZFC.Logic.Arithmetic.ISigma1.Pairing
import YesMetaZFC.Model.Arithmetic.PA.OrderedOperations
import YesMetaZFC.Tactic.ObtainDep

section _merged_0_Pairing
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
end _merged_0_Pairing

section _merged_1_PairingBounds
/-! # 平方区间与配对单射性

最大坐标以关系给出；见证仅在命题证明内消去，不选择宿主数值函数。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Pairing
open Logic FirstOrder Logic.Arithmetic Model.Arithmetic.Pairing
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}

noncomputable def max_l (m n k : num_l ℳ) : Prop :=
  (lt_l m n ∧ k = n) ∨ (¬lt_l m n ∧ k = m)

variable (hD : Theory.Models ℳ Logic.Arithmetic.ISigma1.delta_theory_m)
include hD

theorem interval_m {m n p k : num_l ℳ} (hp : graph_l m n p) (hk : max_l m n k) :
    le_l (mul_l k k) p ∧ lt_l p (mul_l (succ_l k) (succ_l k)) := by
  rcases hk with ⟨h, hk⟩ | ⟨h, hk⟩
  · subst k
    obtain rfl := (of_lt_m h).mp hp
    refine ⟨⟨m, rfl⟩, ?_⟩
    rw [square_succ_m (ISigma1.qf_m hD)]
    apply (lt_succ_m (ISigma1.qf_m hD)).mpr
    exact le_trans_m (ISigma1.qf_m hD) (add_le_add_left_m (ISigma1.qf_m hD) (mul_l n n) (lt_le_m (ISigma1.qf_m hD) h)) ⟨n, rfl⟩
  · subst k
    obtain rfl := (of_not_lt_m h).mp hp
    refine ⟨⟨add_l m n, (add_assoc_m (ISigma1.qf_m hD) (mul_l m m) m n).symm⟩, ?_⟩
    rw [square_succ_m (ISigma1.qf_m hD)]
    exact (lt_succ_m (ISigma1.qf_m hD)).mpr
      (add_le_add_left_m (ISigma1.qf_m hD) (add_l (mul_l m m) m) (le_of_not_lt_m hD h))

theorem max_eq_m {m n a b p k l : num_l ℳ} (hp : graph_l m n p) (hq : graph_l a b p)
    (hk : max_l m n k) (hl : max_l a b l) : k = l := by
  have h₁ := interval_m hD hp hk
  have h₂ := interval_m hD hq hl
  have h₃ (k l : num_l ℳ)
      (hk : lt_l p (mul_l (succ_l k) (succ_l k)))
      (hl : le_l (mul_l l l) p) (h : lt_l k l) : False :=
    lt_irrefl_m (ISigma1.qf_m hD) p (lt_le_trans_m (ISigma1.qf_m hD) hk (le_trans_m (ISigma1.qf_m hD) (square_le_square_m (ISigma1.qf_m hD) h) hl))
  rcases le_total_m hD k l with h | h
  · rcases le_cases_m (ISigma1.qf_m hD) h with h | h
    · exact h
    · exact False.elim (h₃ k l h₁.2 h₂.1 h)
  · rcases le_cases_m (ISigma1.qf_m hD) h with h | h
    · exact h.symm
    · exact False.elim (h₃ l k h₂.2 h₁.1 h)

theorem injective_m (m n a b : num_l ℳ) {p : num_l ℳ}
    (hp : graph_l m n p) (hq : graph_l a b p) : m = a ∧ n = b := by
  rcases hp with ⟨h₂, hp⟩ | ⟨h₂, hp⟩ <;> rcases hq with ⟨h₃, hq⟩ | ⟨h₃, hq⟩
  · have h₁ := max_eq_m hD (Or.inl ⟨h₂, hp⟩) (Or.inl ⟨h₃, hq⟩)
      (Or.inl ⟨h₂, rfl⟩) (Or.inl ⟨h₃, rfl⟩)
    subst b
    exact ⟨add_left_cancel_m (ISigma1.qf_m hD) _ (hp.trans hq.symm), rfl⟩
  · have h₁ := max_eq_m hD (Or.inl ⟨h₂, hp⟩) (Or.inr ⟨h₃, hq⟩)
      (Or.inl ⟨h₂, rfl⟩) (Or.inr ⟨h₃, rfl⟩)
    subst a
    have h₄ := lt_le_trans_m (ISigma1.qf_m hD) h₂ (show le_l n (add_l n b) from ⟨b, rfl⟩)
    exact False.elim (lt_ne_m (ISigma1.qf_m hD) (add_lt_add_left_m (ISigma1.qf_m hD) (mul_l n n) h₄)
      ((hp.trans hq.symm).trans (add_assoc_m (ISigma1.qf_m hD) (mul_l n n) n b)))
  · have h₁ := max_eq_m hD (Or.inr ⟨h₂, hp⟩) (Or.inl ⟨h₃, hq⟩)
      (Or.inr ⟨h₂, rfl⟩) (Or.inl ⟨h₃, rfl⟩)
    subst b
    have h₄ := lt_le_trans_m (ISigma1.qf_m hD) h₃ (show le_l m (add_l m n) from ⟨n, rfl⟩)
    exact False.elim (lt_ne_m (ISigma1.qf_m hD) (add_lt_add_left_m (ISigma1.qf_m hD) (mul_l m m) h₄)
      ((hq.trans hp.symm).trans (add_assoc_m (ISigma1.qf_m hD) (mul_l m m) m n)))
  · have h₁ := max_eq_m hD (Or.inr ⟨h₂, hp⟩) (Or.inr ⟨h₃, hq⟩)
      (Or.inr ⟨h₂, rfl⟩) (Or.inr ⟨h₃, rfl⟩)
    subst a
    exact ⟨rfl, add_left_cancel_m (ISigma1.qf_m hD) _ (hp.trans hq.symm)⟩

theorem exists_unique_m (z : num_l ℳ) :
    ∃ m n, graph_l m n z ∧ ∀ a b, graph_l a b z → a = m ∧ b = n := by
  obtain_dep ⟨m, n, h⟩ := surjective_m hD z
  exact ⟨m, n, h, fun a b h₁ => injective_m hD a b m n h₁ h⟩

end YesMetaZFC.Model.Arithmetic.PA.Pairing
end _merged_1_PairingBounds
