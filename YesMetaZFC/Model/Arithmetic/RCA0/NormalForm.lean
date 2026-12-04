import YesMetaZFC.Model.Arithmetic.RCA0.BoundedCollection
import YesMetaZFC.Model.Arithmetic.RCA0.OmegaInduction
import YesMetaZFC.Model.Arithmetic.RCA0.Bounded

/-! # 正存在公式在带参数 Σ₁ 归纳下的正规形

自由首槽保存统一见证界。有界全称用内部收集一次性界定各个索引的局部见证，
因此证明也适用于非标准长度的初段。模型中的数值上界由加法给出。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
variable {Γ Δ : SortContext τ}

/-- 足够大的统一数界使矩阵为真，而任意成功界都足以恢复原公式。 -/
def Approx_d (φ : Formula τ Γ Δ) (θ : Formula τ Γ (N :: Δ)) : Prop :=
  ∀ (L : Structure.{0,0,0,u} τ), Theory.Models L ParamInd.theory_m → ∀ η : Env L Γ Δ,
    (∀ w : Z2.num_l L, θ.satisfies (η.pushFree w) → φ.satisfies η) ∧
    (φ.satisfies η → ∃ b : Z2.num_l L, ∀ w : Z2.num_l L, Z2.le_l b w → θ.satisfies (η.pushFree w))

/-- 见证界充分大时，有界矩阵保持为真。 -/
theorem approximate_m {φ : Formula τ Γ Δ} (h : Positive_m φ) :
    ∃ θ, Bounded_m θ ∧ Approx_d.{u} φ θ := by
  induction h with
  | @bounded _ _ φ hb =>
    refine ⟨φ.weakenFree N, hb.weaken_m, ?_⟩
    intro L _ η
    exact ⟨fun w => (Formula.satisfies_weakenFree η w φ).mp,
      fun hp => ⟨Z2.zero_l L, fun w _ => (Formula.satisfies_weakenFree η w φ).mpr hp⟩⟩
  | conj _ _ ih jh =>
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨q, hq, eq⟩ := jh
    refine ⟨.conj p q, .conj hp hq, ?_⟩
    intro L hL η
    have hO := Internal.qf_m hL
    refine ⟨fun w h => ⟨(ep L hL η).1 w h.1, (eq L hL η).1 w h.2⟩, ?_⟩
    rintro ⟨a, b⟩
    obtain ⟨i, hi⟩ := (ep L hL η).2 a
    obtain ⟨j, hj⟩ := (eq L hL η).2 b
    obtain ⟨c, ic, jc⟩ := Internal.common_m hO i j
    exact ⟨c, fun w hw => ⟨hi w (PA.le_trans_m hO ic hw), hj w (PA.le_trans_m hO jc hw)⟩⟩
  | disj _ _ ih jh =>
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨q, hq, eq⟩ := jh
    refine ⟨.disj p q, .disj hp hq, ?_⟩
    intro L hL η
    refine ⟨fun w h => h.elim (fun a => .inl ((ep L hL η).1 w a)) (fun b => .inr ((eq L hL η).1 w b)), ?_⟩
    rintro (a | b)
    · obtain ⟨i, hi⟩ := (ep L hL η).2 a; exact ⟨i, fun w hw => Or.inl (hi w hw)⟩
    · obtain ⟨i, hi⟩ := (eq L hL η).2 b; exact ⟨i, fun w hw => Or.inr (hi w hw)⟩
  | ex _ ih =>
    obtain ⟨p, hp, ep⟩ := ih
    refine ⟨ex_lt_m (.fvar .here) p, .ex _ hp, ?_⟩
    intro L hL η
    have hO := Internal.qf_m hL
    constructor
    · intro w h
      obtain ⟨x, _, hx⟩ := (Internal.ex_m _ _ _).mp h
      exact ⟨x, (ep L hL (η.pushBound x)).1 w hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := (ep L hL (η.pushBound x)).2 hx
      obtain ⟨b, ib, xb⟩ := Internal.bound_m hO i x
      exact ⟨b, fun w hw => (Internal.ex_m _ _ _).mpr ⟨x, PA.le_trans_m hO xb hw, hi w (PA.le_trans_m hO ib hw)⟩⟩
  | all t _ ih =>
    obtain ⟨p, hp, ep⟩ := ih
    refine ⟨all_lt_m (t.weakenFree N) (ex_lt_m (.fvar .here) (p.abstractFreeTop.weakenFree N)),
      .all _ (.ex _ hp.abstract_m.weaken_m), ?_⟩
    intro L hL η
    have hO := Internal.qf_m hL
    have eval (b i w : Z2.num_l L) := (Formula.satisfies_weakenFree ((η.pushBound i).pushBound w) b p.abstractFreeTop).trans
      (Formula.satisfies_abstractFreeTop (η.pushBound i) w p)
    constructor
    · intro b h
      apply (Internal.all_m _ _ _).mpr
      intro i hi
      obtain ⟨w, _, hw⟩ := (Internal.ex_m _ _ _).mp ((Internal.all_m _ _ _).mp h i (by rwa [Term.eval_weakenFree]))
      exact (ep L hL (η.pushBound i)).1 w ((eval b i w).mp hw)
    · intro h
      have hit (i : Z2.num_l L) (hi : Z2.lt_l i (t.eval η)) : ∃ w, p.satisfies ((η.pushBound i).pushFree w) := by
        obtain ⟨w, hw⟩ := (ep L hL (η.pushBound i)).2 ((Internal.all_m _ _ _).mp h i hi)
        exact ⟨w, hw w (PA.le_refl_m (Fragment.robinson_m hO) _)⟩
      obtain ⟨b, hb⟩ := Collection.uniform_m hL p hp η (t.eval η) hit
      refine ⟨b, fun w hw => (Internal.all_m _ _ _).mpr (fun i hi => ?_)⟩
      obtain ⟨u, ub, hu⟩ := hb i (by rwa [Term.eval_weakenFree] at hi)
      exact (Internal.ex_m _ _ _).mpr ⟨u, PA.le_trans_m hO ub hw, (eval w i u).mpr hu⟩

/-- 正存在公式可用一个数见证和有界矩阵表示。 -/
theorem exists_bounded_m {φ : Formula τ Γ Δ} (h : Positive_m φ) :
    ∃ θ : Formula τ Γ (N :: Δ), Bounded_m θ ∧
      ∀ (L : Structure.{0,0,0,u} τ), Theory.Models L ParamInd.theory_m → ∀ η : Env L Γ Δ,
        (∃ w : Z2.num_l L, θ.satisfies (η.pushFree w)) ↔ φ.satisfies η := by
  obtain ⟨θ, hθ, e⟩ := approximate_m.{u} h
  refine ⟨θ, hθ, fun L hL η => ?_⟩
  obtain ⟨sound, complete⟩ := e L hL η
  refine ⟨fun ⟨w, h⟩ => sound w h, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := complete h
  exact ⟨b, hb b (PA.le_refl_m (Fragment.robinson_m (Internal.qf_m hL)) _)⟩

theorem internal_normal_forms_m {φ : Formula τ Γ Δ} (h : Positive_m φ) :
    ∃ p q : Formula τ Γ Δ, Sigma1_m p ∧ Pi1_m q ∧
      ∀ (L : Structure.{0,0,0,u} τ), Theory.Models L ParamInd.theory_m → ∀ η : Env L Γ Δ,
        (p.satisfies η ↔ φ.satisfies η) ∧ (q.satisfies η ↔ ¬φ.satisfies η) := by
  obtain ⟨θ, hθ, e⟩ := exists_bounded_m.{u} h
  refine ⟨θ.existsFreeTop N, (Formula.neg θ).forallFreeTop N, .ex (.bounded hθ.abstract_m),
    .all (.bounded (Bounded_m.neg hθ).abstract_m), ?_⟩
  intro L hL η
  have ok := e L hL η
  simp only [Formula.satisfies_existsFreeTop, Formula.satisfies_forallFreeTop, Formula.satisfies]
  exact ⟨ok, (not_exists).symm.trans (not_congr ok)⟩

/-- 任意非空标准数域集族均可直接使用同一正规形。 -/
theorem normal_forms_m {φ : Formula τ Γ Δ} (h : Positive_m φ) :
    ∃ p q : Formula τ Γ Δ, Sigma1_m p ∧ Pi1_m q ∧
      ∀ (C : (Nat → Prop) → Prop) (hC : Nonempty {P // C P}) (η : Env (Z2.set_structure_l standard_m C hC) Γ Δ),
        (p.satisfies η ↔ φ.satisfies η) ∧ (q.satisfies η ↔ ¬φ.satisfies η) := by
  obtain ⟨p, q, hp, hq, e⟩ := internal_normal_forms_m.{0} h
  exact ⟨p, q, hp, hq, fun C hC η => e _ (omega_induction_m C hC) η⟩

end YesMetaZFC.Model.Arithmetic.RCA0
