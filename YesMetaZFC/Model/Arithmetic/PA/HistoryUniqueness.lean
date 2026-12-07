import YesMetaZFC.Model.Arithmetic.PA.BetaSequence
import YesMetaZFC.Logic.Arithmetic.History

section _merged_0_BetaExtension
/-! # 内部 β 序列的单点延长

通过实际算术公式重新编码旧截段与末值。长度 n 是模型数，不使用宿主列表。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Beta
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}
variable (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
include hPA

theorem extend_m (b c n v : num_l ℳ) :
    ∃ d e, graph_l d e n v ∧
      ∀ i, lt_l i n → ∀ a, graph_l d e i a ↔ graph_l b c i a := by
  let φ : OpenFormula signature_m [.num, .num, .num, .num, .num, .num] :=
    .disj (.conj (lt_m (.fvar (.there .here)) (.fvar (.there (.there .here))))
      (Logic.Arithmetic.Beta.graph_m (.fvar (.there (.there (.there (.there (.there .here))))))
        (.fvar (.there (.there (.there (.there .here))))) (.fvar (.there .here)) (.fvar .here)))
      (.conj (.equal (.fvar (.there .here)) (.fvar (.there (.there .here))))
        (.equal (.fvar .here) (.fvar (.there (.there (.there .here))))))
  let η := ((((Env.empty (M := ℳ)).pushFree b).pushFree c).pushFree v).pushFree n
  have hφ (i a : num_l ℳ) : φ.satisfies ((η.pushFree i).pushFree a) ↔
      (lt_l i n ∧ graph_l b c i a) ∨ (i = n ∧ a = v) := by
    simp only [φ, Formula.satisfies, lt_sat_m, graph_sat_m]
    rfl
  obtain_dep ⟨d, e, h⟩ := sequence_m hPA φ η (succ_l n) (by
    intro i hi
    rcases le_cases_m (PA.qf_models_m hPA) ((lt_succ_m (PA.qf_models_m hPA)).mp hi) with hEq | hi
    · subst i
      refine ⟨v, (hφ n v).mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      intro a ha
      rcases (hφ n a).mp ha with ha | ha
      · exact False.elim (lt_irrefl_m (PA.qf_models_m hPA) n ha.1)
      · exact ha.2
    · obtain ⟨a, ha⟩ := total_m hPA b c i
      refine ⟨a, (hφ i a).mpr (Or.inl ⟨hi, ha⟩), ?_⟩
      intro z hz
      rcases (hφ i z).mp hz with hz | hz
      · exact unique_m hPA hz.2 ha
      · exact False.elim (lt_irrefl_m (PA.qf_models_m hPA) n (hz.1 ▸ hi)))
  refine ⟨d, e, (h n ((lt_succ_m (PA.qf_models_m hPA)).mpr (le_refl_m (PA.q_models_m hPA) n)) v).mpr
    ((hφ n v).mpr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
  intro i hi a
  rw [h i ((lt_succ_m (PA.qf_models_m hPA)).mpr (lt_le_m (PA.qf_models_m hPA) hi)) a, hφ]
  constructor
  · rintro (ha | ha)
    · exact ha.2
    · exact False.elim (lt_irrefl_m (PA.qf_models_m hPA) n (ha.1 ▸ hi))
  · exact fun ha => Or.inl ⟨hi, ha⟩

theorem singleton_m (a : num_l ℳ) : ∃ b c, graph_l b c (zero_l ℳ) a := by
  obtain_dep ⟨b, c, h, _⟩ := extend_m hPA (zero_l ℳ) (zero_l ℳ) (zero_l ℳ) a
  exact ⟨b, c, h⟩

end YesMetaZFC.Model.Arithmetic.PA.Beta
end _merged_0_BetaExtension

section _merged_1_History
/-! # 任意 PA 模型中的有限计算历史

初值和转移关系与其公式分别传入；最终总性使用实际历史存在公式归纳。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.History
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}

noncomputable def graph_l (F : num_l ℳ → num_l ℳ → Prop)
    (G : num_l ℳ → num_l ℳ → num_l ℳ → num_l ℳ → Prop) (x n y : num_l ℳ) : Prop :=
  ∃ b c, (∃ a, F x a ∧ Beta.graph_l b c (zero_l ℳ) a) ∧ Beta.graph_l b c n y ∧
    ∀ i, lt_l i n → ∃ a d, Beta.graph_l b c i a ∧ Beta.graph_l b c (succ_l i) d ∧ G x i a d

variable (F : Logic.Arithmetic.History.binary_m) (G : Logic.Arithmetic.History.quaternary_m)
variable (R : num_l ℳ → num_l ℳ → Prop)
variable (S : num_l ℳ → num_l ℳ → num_l ℳ → num_l ℳ → Prop)
variable (hF : ∀ {Γ Δ} (η : Env ℳ Γ Δ) (x a : Term signature_m Γ Δ .num),
  (F x a).satisfies η ↔ R (x.eval η) (a.eval η))
variable (hG : ∀ {Γ Δ} (η : Env ℳ Γ Δ) (x i a d : Term signature_m Γ Δ .num),
  (G x i a d).satisfies η ↔ S (x.eval η) (i.eval η) (a.eval η) (d.eval η))

include hF hG in
theorem graph_sat_m {Γ Δ : SortContext signature_m} (η : Env ℳ Γ Δ)
    (x n y : Term signature_m Γ Δ .num) :
    (Logic.Arithmetic.History.graph_m F G x n y).satisfies η ↔
      graph_l R S (x.eval η) (n.eval η) (y.eval η) := by
  simp only [Logic.Arithmetic.History.graph_m, Logic.Arithmetic.History.initial_m,
    Logic.Arithmetic.History.steps_m, Logic.Arithmetic.History.transition_m,
    Formula.satisfies, hF, hG, Beta.graph_sat_m, lt_sat_m, Term.eval_weakenBound,
    zero_m, succ_m, Term.eval, Arguments.eval]
  rfl

variable (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
include hPA

theorem zero_m {x a : num_l ℳ} (ha : R x a) : graph_l R S x (zero_l ℳ) a := by
  obtain_dep ⟨b, c, hb⟩ := Beta.singleton_m hPA a
  refine ⟨b, c, ⟨a, ha, hb⟩, hb, ?_⟩
  intro i hi
  exact False.elim (not_lt_of_le_m (PA.qf_models_m hPA) (zero_le_m (PA.qf_models_m hPA) i) hi)

theorem step_m {x n y z : num_l ℳ} (h : graph_l R S x n y) (hz : S x n y z) :
    graph_l R S x (succ_l n) z := by
  obtain_dep ⟨b, c, ⟨a, hFa, h₀⟩, hn, hS⟩ := h
  obtain_dep ⟨d, e, hz', h⟩ := Beta.extend_m hPA b c (succ_l n) z
  have hns := (lt_succ_m (PA.qf_models_m hPA)).mpr (le_refl_m (PA.q_models_m hPA) n)
  have h₀s := (lt_succ_m (PA.qf_models_m hPA)).mpr (zero_le_m (PA.qf_models_m hPA) n)
  refine ⟨d, e, ⟨a, hFa, (h _ h₀s a).mpr h₀⟩, hz', ?_⟩
  intro i hi
  rcases le_cases_m (PA.qf_models_m hPA) ((lt_succ_m (PA.qf_models_m hPA)).mp hi) with hEq | hin
  · subst i
    exact ⟨y, z, (h n hns y).mpr hn, hz', hz⟩
  · obtain_dep ⟨a, v, ha, hv, hG⟩ := hS i hin
    exact ⟨a, v, (h i hi a).mpr ha,
      (h (succ_l i) ((lt_succ_m (PA.qf_models_m hPA)).mpr hin) v).mpr hv, hG⟩

include hF hG in
theorem total_m (hR : ∀ x, ∃ a, R x a) (hS : ∀ x i a, ∃ d, S x i a d) (x n : num_l ℳ) :
    ∃ y, graph_l R S x n y := by
  let φ : OpenFormula signature_m [.num, .num] := .existsE .num
    (Logic.Arithmetic.History.graph_m F G (.fvar (.there .here)) (.fvar .here) (.bvar .here))
  have hφ (n : num_l ℳ) : φ.satisfies ((Env.empty.pushFree x).pushFree n) ↔
      ∃ y, graph_l R S x n y := by
    simp only [φ, Formula.satisfies, graph_sat_m F G R S hF hG]
    rfl
  apply induct_m hPA φ (Env.empty.pushFree x) (fun n => ∃ y, graph_l R S x n y) hφ ?_ ?_ n
  · obtain ⟨a, ha⟩ := hR x
    exact ⟨a, zero_m R S hPA ha⟩
  · rintro i ⟨a, ha⟩
    obtain ⟨d, hd⟩ := hS x i a
    exact ⟨d, step_m R S hPA ha hd⟩

end YesMetaZFC.Model.Arithmetic.PA.History
end _merged_1_History

section _merged_2_HistoryUniqueness
/-! # 确定性转移的内部历史唯一性

归纳公式比较两份 β 码在同一位置的读值；只在给定内部长度以内使用转移条件。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.History
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}
variable (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
include hPA

theorem unique_m {R : num_l ℳ → num_l ℳ → Prop}
    {S : num_l ℳ → num_l ℳ → num_l ℳ → num_l ℳ → Prop}
    (hR : ∀ x a d, R x a → R x d → a = d)
    (hS : ∀ x i a d e, S x i a d → S x i a e → d = e)
    {x n y z : num_l ℳ} (hy : graph_l R S x n y) (hz : graph_l R S x n z) : y = z := by
  obtain_dep ⟨b, c, ⟨a, hRa, ha⟩, hy, h₁⟩ := hy
  obtain_dep ⟨d, e, ⟨v, hRv, hv⟩, hz, h₂⟩ := hz
  let φ : OpenFormula signature_m [.num, .num, .num, .num, .num, .num] :=
    .imp (le_m (.fvar .here) (.fvar (.there .here)))
      (.forallE .num (.forallE .num (.imp
        (Logic.Arithmetic.Beta.graph_m (.fvar (.there (.there .here)))
          (.fvar (.there (.there (.there .here)))) (.fvar .here) (.bvar (.there .here)))
        (.imp (Logic.Arithmetic.Beta.graph_m (.fvar (.there (.there (.there (.there .here)))))
          (.fvar (.there (.there (.there (.there (.there .here)))))) (.fvar .here) (.bvar .here))
          (.equal (.bvar (.there .here)) (.bvar .here))))))
  let η := (((((Env.empty (M := ℳ)).pushFree e).pushFree d).pushFree c).pushFree b).pushFree n
  have hφ (i : num_l ℳ) : φ.satisfies (η.pushFree i) ↔
      (le_l i n → ∀ p q, Beta.graph_l b c i p → Beta.graph_l d e i q → p = q) := by
    simp only [φ, Formula.satisfies, le_sat_m, Beta.graph_sat_m]
    rfl
  have h := induct_m hPA φ η
    (fun i => le_l i n → ∀ p q, Beta.graph_l b c i p → Beta.graph_l d e i q → p = q) hφ
    (by
      intro _ p q hp hq
      exact (Beta.unique_m hPA hp ha).trans ((hR x a v hRa hRv).trans (Beta.unique_m hPA hv hq)))
    (by
      intro i hi hin p q hp hq
      obtain_dep ⟨r, s, hr, hs, hS₁⟩ := h₁ i hin
      obtain_dep ⟨t, w, ht, hw, hS₂⟩ := h₂ i hin
      have hrt := hi (lt_le_m (PA.qf_models_m hPA) hin) r t hr ht
      subst t
      exact (Beta.unique_m hPA hp hs).trans
        ((hS x i r s w hS₁ hS₂).trans (Beta.unique_m hPA hw hq)))
  exact h n (le_refl_m (PA.q_models_m hPA) n) y z hy hz

end YesMetaZFC.Model.Arithmetic.PA.History
end _merged_2_HistoryUniqueness
