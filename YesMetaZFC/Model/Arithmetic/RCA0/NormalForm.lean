import YesMetaZFC.Logic.Arithmetic.RCA0.Collection
import YesMetaZFC.Model.Arithmetic.RCA0.InternalOrder
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Model.Arithmetic.RCA0.OmegaInduction
import YesMetaZFC.Model.Arithmetic.RCA0.Bounded

section _merged_0_BoundedCollection
/-! # Σ₁ 归纳在任意数域中收集有界矩阵的见证 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Collection
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.RCA0.Collection
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
variable {L : Structure.{0,0,0,u} τ} {Δ Θ : SortContext τ}
local_alias "D" => Z2.num_l L

private theorem lift_sat_m (r : VariableRenaming Δ Θ) (φ : Matrix_m Δ) (η : Env L [] Δ) (ν : Env L [] Θ)
    (same : ∀ {s} (v : Variable Δ s), ν.freeVal (r v) = η.freeVal v) (b i y : D) :
    (lift_m r φ).satisfies (((ν.pushBound b).pushBound i).pushBound y) ↔ φ.satisfies ((η.pushBound i).pushBound y) := by
  let μ := ((ν.pushBound b).pushBound i).pushBound y
  apply (Formula.satisfies_substitute μ (.map bind_m (fun v => .fvar (r v))) φ).trans
  apply Iff.of_eq
  apply congrArg (fun e => φ.satisfies e)
  apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there v => cases v with | here => rfl | there v => cases v
  · exact fun v => same v

/-- 收集闭句所量化的参数、初段与见证都取自给定模型。 -/
theorem collect_iff_m (φ : Matrix_m Δ) : (collect_m φ).TrueIn L ↔ ∀ (η : Env L [] Δ) (K : D),
    (∀ i : D, Z2.lt_l i K → ∃ y : D, φ.satisfies ((η.pushBound i).pushBound y)) →
    ∃ b : D, ∀ i : D, Z2.lt_l i K → ∃ y : D, Z2.lt_l y b ∧ φ.satisfies ((η.pushBound i).pushBound y) := by
  have eval (η : Env L [] Δ) (K : D) :
      (Formula.imp (premise_m φ) (conclusion_m φ)).satisfies (η.pushFree K) ↔
        ((∀ i : D, Z2.lt_l i K → ∃ y : D, φ.satisfies ((η.pushBound i).pushBound y)) →
         ∃ b : D, ∀ i : D, Z2.lt_l i K → ∃ y : D, Z2.lt_l y b ∧ φ.satisfies ((η.pushBound i).pushBound y)) := by
    have e := lift_sat_m (Θ := N :: Δ) (fun v => .there v) φ η (η.pushFree K) (fun _ => rfl)
    simp only [premise_m, conclusion_m, Formula.satisfies, Internal.all_m, Internal.ex_m, e]
    change ((∀ i : D, Z2.lt_l i K → ∃ y : D, (φ.weakenFree N).satisfies (((η.pushBound i).pushBound y).pushFree K)) → _) ↔ _
    simp only [Formula.satisfies_weakenFree]
    exact Iff.rfl
  rw [Formula.TrueIn, collect_m, Automation.ModelClosure.forall_close_iff]
  refine ⟨fun h η K => (eval η K).mp (h _), ?_⟩
  intro h ν
  let η : Env L [] Δ := ⟨ν.boundVal, fun i => ν.freeVal (.there i)⟩
  have e : η.pushFree (ν.freeVal (Variable.here (s := N))) = ν := by
    apply Env.ext
    · exact fun _ => rfl
    · intro s i; cases i <;> rfl
  rw [← e]
  exact (eval η _).mpr (h η _)

private theorem cap_sat_m (φ : Matrix_m Δ) (η : Env L [] Δ) (K n : D) :
    (cap_m φ).satisfies ((η.pushFree K).pushFree n) ↔ ∃ b : D, ∀ i : D, Z2.lt_l i n → Z2.lt_l i K →
      ∃ y : D, Z2.lt_l y b ∧ φ.satisfies ((η.pushBound i).pushBound y) := by
  have e := lift_sat_m (Θ := N :: N :: Δ) (fun v => .there (.there v)) φ η ((η.pushFree K).pushFree n) (fun _ => rfl)
  simp only [cap_m, Formula.satisfies, Internal.all_m, Internal.ex_m, Z2.lt_sat_m, e]
  rfl

theorem bounded_m (h : Theory.Models L ParamInd.theory_m) (φ : Matrix_m Δ) (hφ : Bounded_m φ) (η : Env L [] Δ) (K : D)
    (hit : ∀ i : D, Z2.lt_l i K → ∃ y : D, φ.satisfies ((η.pushBound i).pushBound y)) :
    ∃ b : D, ∀ i : D, Z2.lt_l i K → ∃ y : D, Z2.lt_l y b ∧ φ.satisfies ((η.pushBound i).pushBound y) := by
  have hO := Internal.qf_m h
  let cap (n : D) := ∃ b : D, ∀ i : D, Z2.lt_l i n → Z2.lt_l i K →
    ∃ y : D, Z2.lt_l y b ∧ φ.satisfies ((η.pushBound i).pushBound y)
  have init : cap (Z2.zero_l L) := ⟨Z2.zero_l L, fun i hi => (Internal.no_lt_zero_m hO i hi).elim⟩
  have step (n : D) (old : cap n) : cap (Z2.succ_l n) := by
    obtain_dep ⟨b, hb⟩ := old
    obtain ⟨c, bc, extend⟩ : ∃ c : D, Z2.le_l b c ∧
        (Z2.lt_l n K → ∃ y : D, Z2.lt_l y c ∧ φ.satisfies ((η.pushBound n).pushBound y)) := by
      by_cases hk : Z2.lt_l n K
      · obtain_dep ⟨y, hy⟩ := hit n hk
        obtain_dep ⟨c, bc, yc⟩ := Internal.bound_m hO b y
        exact ⟨c, bc, fun _ => ⟨y, yc, hy⟩⟩
      · exact ⟨b, PA.le_refl_m (Fragment.robinson_m hO) b, fun hn => (hk hn).elim⟩
    refine ⟨c, fun i hi ik => ?_⟩
    rcases Internal.succ_cases_m hO hi with rfl | lt
    · exact extend ik
    · obtain_dep ⟨y, le, hy⟩ := hb i lt ik
      exact ⟨y, PA.le_trans_m hO le bc, hy⟩
  obtain_dep ⟨b, hb⟩ := Internal.induct_m h (cap_m φ) (cap_sigma_m hφ) (η.pushFree K) cap (cap_sat_m φ η K) init step K
  exact ⟨b, fun i hi => hb i hi hi⟩

/-- 原环境中有限个绑定、自由参数均以新自由槽命名，不在载体上选取代表函数。 -/
private theorem slots_m {Γ Δ : SortContext τ} (η : Env L Γ Δ) :
    ∃ (Θ : SortContext τ) (ν : Env L [] Θ) (b : VariableRenaming Γ Θ) (f : VariableRenaming Δ Θ),
      (∀ {s} (i : Variable Γ s), ν.freeVal (b i) = η.boundVal i) ∧
      (∀ {s} (i : Variable Δ s), ν.freeVal (f i) = η.freeVal i) := by
  induction Γ with
  | nil => exact_pack ⟨Δ, η, (fun i => nomatch i), (fun i => i), (fun i => nomatch i), fun _ => rfl⟩
  | cons s Γ ih =>
    let old : Env L Γ Δ := ⟨fun i => η.boundVal (.there i), η.freeVal⟩
    obtain_dep ⟨Θ, ν, b, f, hb, hf⟩ := ih old
    let lift : VariableRenaming (s::Γ) (s::Θ) := fun i => match i with
      | .here => .here
      | .there j => .there (b j)
    refine_pack ⟨s::Θ, ν.pushFree (η.boundVal .here), lift, (fun i => .there (f i)), ?_, fun i => hf i⟩
    intro t i; cases i with | here => rfl | there i => exact hb i

/-- 外层环境任意时收集自由首槽的数值见证，供归一化有界全称使用。 -/
theorem uniform_m (h : Theory.Models L ParamInd.theory_m) {Γ Δ : SortContext τ}
    (p : Formula τ (N :: Γ) (N :: Δ)) (hp : Bounded_m p) (η : Env L Γ Δ) (K : D)
    (hit : ∀ i : D, Z2.lt_l i K → ∃ w : D, p.satisfies ((η.pushBound i).pushFree w)) :
    ∃ b : D, ∀ i : D, Z2.lt_l i K → ∃ w : D, Z2.lt_l w b ∧ p.satisfies ((η.pushBound i).pushFree w) := by
  obtain_dep ⟨Θ, ν, b, f, eb, ef⟩ := slots_m η
  let sb : VariableSubstitution τ (N::Γ) [N,N] Θ := fun v => match v with
    | .here => .bvar (.there .here)
    | .there v => .fvar (b v)
  let sf : VariableSubstitution τ (N::Δ) [N,N] Θ := fun v => match v with
    | .here => .bvar .here
    | .there v => .fvar (f v)
  let q := p.substituteMapped sb sf
  have eq (i w : D) : q.satisfies ((ν.pushBound i).pushBound w) ↔ p.satisfies ((η.pushBound i).pushFree w) := by
    apply (Formula.satisfies_substitute ((ν.pushBound i).pushBound w) (.map sb sf) p).trans
    apply Iff.of_eq
    apply congrArg (fun e => p.satisfies e)
    apply Env.ext
    · intro t v; cases v with | here => rfl | there v => exact eb v
    · intro t v; cases v with | here => rfl | there v => exact ef v
  obtain_dep ⟨a, ha⟩ := bounded_m h q (hp.subst_m sb sf) ν K (fun i hi => (hit i hi).imp (fun w hw => (eq i w).mpr hw))
  exact ⟨a, fun i hi => (ha i hi).imp (fun w hw => ⟨hw.1, (eq i w).mp hw.2⟩)⟩

end YesMetaZFC.Model.Arithmetic.RCA0.Collection
end _merged_0_BoundedCollection

section _merged_1_NormalForm
/-! # 正存在公式在带参数 Σ₁ 归纳下的正规形

自由首槽保存统一见证界。有界全称用内部收集一次性界定各个索引的局部见证，
因此证明也适用于非标准长度的初段。模型中的数值上界由加法给出。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
variable {Γ Δ : SortContext τ}

/-- 足够大的统一数界使矩阵为真，而任意成功界都足以恢复原公式。 -/
noncomputable def Approx_d (φ : Formula τ Γ Δ) (θ : Formula τ Γ (N :: Δ)) : Prop :=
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
    obtain_dep ⟨p, hp, ep⟩ := ih
    obtain_dep ⟨q, hq, eq⟩ := jh
    refine ⟨.conj p q, .conj hp hq, ?_⟩
    intro L hL η
    have hO := Internal.qf_m hL
    refine ⟨fun w h => ⟨(ep L hL η).1 w h.1, (eq L hL η).1 w h.2⟩, ?_⟩
    rintro ⟨a, b⟩
    obtain_dep ⟨i, hi⟩ := (ep L hL η).2 a
    obtain_dep ⟨j, hj⟩ := (eq L hL η).2 b
    obtain_dep ⟨c, ic, jc⟩ := Internal.common_m hO i j
    exact ⟨c, fun w hw => ⟨hi w (PA.le_trans_m hO ic hw), hj w (PA.le_trans_m hO jc hw)⟩⟩
  | disj _ _ ih jh =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    obtain_dep ⟨q, hq, eq⟩ := jh
    refine ⟨.disj p q, .disj hp hq, ?_⟩
    intro L hL η
    refine ⟨fun w h => h.elim (fun a => .inl ((ep L hL η).1 w a)) (fun b => .inr ((eq L hL η).1 w b)), ?_⟩
    rintro (a | b)
    · obtain_dep ⟨i, hi⟩ := (ep L hL η).2 a; exact ⟨i, fun w hw => Or.inl (hi w hw)⟩
    · obtain_dep ⟨i, hi⟩ := (eq L hL η).2 b; exact ⟨i, fun w hw => Or.inr (hi w hw)⟩
  | ex _ ih =>
    obtain_dep ⟨p, hp, ep⟩ := ih
    refine ⟨ex_lt_m (.fvar .here) p, .ex _ hp, ?_⟩
    intro L hL η
    have hO := Internal.qf_m hL
    constructor
    · intro w h
      obtain_dep ⟨x, _, hx⟩ := (Internal.ex_m _ _ _).mp h
      exact ⟨x, (ep L hL (η.pushBound x)).1 w hx⟩
    · rintro ⟨x, hx⟩
      obtain_dep ⟨i, hi⟩ := (ep L hL (η.pushBound x)).2 hx
      obtain_dep ⟨b, ib, xb⟩ := Internal.bound_m hO i x
      exact ⟨b, fun w hw => (Internal.ex_m _ _ _).mpr ⟨x, PA.le_trans_m hO xb hw, hi w (PA.le_trans_m hO ib hw)⟩⟩
  | all t _ ih =>
    obtain_dep ⟨p, hp, ep⟩ := ih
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
      obtain_dep ⟨w, _, hw⟩ := (Internal.ex_m _ _ _).mp ((Internal.all_m _ _ _).mp h i (by rwa [Term.eval_weakenFree]))
      exact (ep L hL (η.pushBound i)).1 w ((eval b i w).mp hw)
    · intro h
      have hit (i : Z2.num_l L) (hi : Z2.lt_l i (t.eval η)) : ∃ w, p.satisfies ((η.pushBound i).pushFree w) := by
        obtain_dep ⟨w, hw⟩ := (ep L hL (η.pushBound i)).2 ((Internal.all_m _ _ _).mp h i hi)
        exact ⟨w, hw w (PA.le_refl_m (Fragment.robinson_m hO) _)⟩
      obtain_dep ⟨b, hb⟩ := Collection.uniform_m hL p hp η (t.eval η) hit
      refine ⟨b, fun w hw => (Internal.all_m _ _ _).mpr (fun i hi => ?_)⟩
      obtain_dep ⟨u, ub, hu⟩ := hb i (by rwa [Term.eval_weakenFree] at hi)
      exact (Internal.ex_m _ _ _).mpr ⟨u, PA.le_trans_m hO ub hw, (eval w i u).mpr hu⟩

/-- 正存在公式可用一个数见证和有界矩阵表示。 -/
theorem exists_bounded_m {φ : Formula τ Γ Δ} (h : Positive_m φ) :
    ∃ θ : Formula τ Γ (N :: Δ), Bounded_m θ ∧
      ∀ (L : Structure.{0,0,0,u} τ), Theory.Models L ParamInd.theory_m → ∀ η : Env L Γ Δ,
        (∃ w : Z2.num_l L, θ.satisfies (η.pushFree w)) ↔ φ.satisfies η := by
  obtain_dep ⟨θ, hθ, e⟩ := approximate_m.{u} h
  refine ⟨θ, hθ, fun L hL η => ?_⟩
  obtain_dep ⟨sound, complete⟩ := e L hL η
  refine ⟨fun ⟨w, h⟩ => sound w h, ?_⟩
  intro h
  obtain_dep ⟨b, hb⟩ := complete h
  exact ⟨b, hb b (PA.le_refl_m (Fragment.robinson_m (Internal.qf_m hL)) _)⟩

theorem internal_normal_forms_m {φ : Formula τ Γ Δ} (h : Positive_m φ) :
    ∃ p q : Formula τ Γ Δ, Sigma1_m p ∧ Pi1_m q ∧
      ∀ (L : Structure.{0,0,0,u} τ), Theory.Models L ParamInd.theory_m → ∀ η : Env L Γ Δ,
        (p.satisfies η ↔ φ.satisfies η) ∧ (q.satisfies η ↔ ¬φ.satisfies η) := by
  obtain_dep ⟨θ, hθ, e⟩ := exists_bounded_m.{u} h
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
  obtain_dep ⟨p, q, hp, hq, e⟩ := internal_normal_forms_m.{0} h
  exact ⟨p, q, hp, hq, fun C hC η => e _ (omega_induction_m C hC) η⟩

end YesMetaZFC.Model.Arithmetic.RCA0
end _merged_1_NormalForm
