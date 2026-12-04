import YesMetaZFC.Logic.Arithmetic.RCA0.Collection
import YesMetaZFC.Model.Arithmetic.RCA0.InternalOrder

/-! # Σ₁ 归纳在任意数域中收集有界矩阵的见证 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Collection
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.RCA0.Collection
set_option autoImplicit false
universe u
local notation "τ" => Logic.Arithmetic.Z2.signature_m
local notation "N" => Logic.Arithmetic.Z2.sort_m.num
variable {L : Structure.{0,0,0,u} τ} {Δ Θ : SortContext τ}
local notation "D" => Z2.num_l L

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
    obtain ⟨b, hb⟩ := old
    obtain ⟨c, bc, extend⟩ : ∃ c : D, Z2.le_l b c ∧
        (Z2.lt_l n K → ∃ y : D, Z2.lt_l y c ∧ φ.satisfies ((η.pushBound n).pushBound y)) := by
      by_cases hk : Z2.lt_l n K
      · obtain ⟨y, hy⟩ := hit n hk
        obtain ⟨c, bc, yc⟩ := Internal.bound_m hO b y
        exact ⟨c, bc, fun _ => ⟨y, yc, hy⟩⟩
      · exact ⟨b, PA.le_refl_m (Fragment.robinson_m hO) b, fun hn => (hk hn).elim⟩
    refine ⟨c, fun i hi ik => ?_⟩
    rcases Internal.succ_cases_m hO hi with rfl | lt
    · exact extend ik
    · obtain ⟨y, le, hy⟩ := hb i lt ik
      exact ⟨y, PA.le_trans_m hO le bc, hy⟩
  obtain ⟨b, hb⟩ := Internal.induct_m h (cap_m φ) (cap_sigma_m hφ) (η.pushFree K) cap (cap_sat_m φ η K) init step K
  exact ⟨b, fun i hi => hb i hi hi⟩

/-- 原环境中有限个绑定、自由参数均以新自由槽命名，不在载体上选取代表函数。 -/
private theorem slots_m {Γ Δ : SortContext τ} (η : Env L Γ Δ) :
    ∃ (Θ : SortContext τ) (ν : Env L [] Θ) (b : VariableRenaming Γ Θ) (f : VariableRenaming Δ Θ),
      (∀ {s} (i : Variable Γ s), ν.freeVal (b i) = η.boundVal i) ∧
      (∀ {s} (i : Variable Δ s), ν.freeVal (f i) = η.freeVal i) := by
  induction Γ with
  | nil => exact ⟨Δ, η, (fun i => nomatch i), (fun i => i), (fun i => nomatch i), fun _ => rfl⟩
  | cons s Γ ih =>
    let old : Env L Γ Δ := ⟨fun i => η.boundVal (.there i), η.freeVal⟩
    obtain ⟨Θ, ν, b, f, hb, hf⟩ := ih old
    let lift : VariableRenaming (s::Γ) (s::Θ) := fun i => match i with
      | .here => .here
      | .there j => .there (b j)
    refine ⟨s::Θ, ν.pushFree (η.boundVal .here), lift, (fun i => .there (f i)), ?_, fun i => hf i⟩
    intro t i; cases i with | here => rfl | there i => exact hb i

/-- 外层环境任意时收集自由首槽的数值见证，供归一化有界全称使用。 -/
theorem uniform_m (h : Theory.Models L ParamInd.theory_m) {Γ Δ : SortContext τ}
    (p : Formula τ (N :: Γ) (N :: Δ)) (hp : Bounded_m p) (η : Env L Γ Δ) (K : D)
    (hit : ∀ i : D, Z2.lt_l i K → ∃ w : D, p.satisfies ((η.pushBound i).pushFree w)) :
    ∃ b : D, ∀ i : D, Z2.lt_l i K → ∃ w : D, Z2.lt_l w b ∧ p.satisfies ((η.pushBound i).pushFree w) := by
  obtain ⟨Θ, ν, b, f, eb, ef⟩ := slots_m η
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
  obtain ⟨a, ha⟩ := bounded_m h q (hp.subst_m sb sf) ν K (fun i hi => (hit i hi).imp (fun w hw => (eq i w).mpr hw))
  exact ⟨a, fun i hi => (ha i hi).imp (fun w hw => ⟨hw.1, (eq i w).mp hw.2⟩)⟩

end YesMetaZFC.Model.Arithmetic.RCA0.Collection
