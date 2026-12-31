import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Topology
open scoped ENNReal

/-! # 正金额倍增的局部交换判据与唯一的圣彼得堡混合

先在任意可测空间和可测自映射上证明几何展开。使用实数测度值
和有限测度差，不要求较小金额具有有限期望。
-/
namespace YesMetaZFC.Envelopes
noncomputable section
universe u
variable {α : Type u} [MeasurableSpace α] {T : α → α} {μ ρ : Measure α}

def Local_l (T : α → α) (μ : Measure α) : Prop :=
  ∀ A : Set α, MeasurableSet A → μ.real (T ⁻¹' A) ≤ 2*μ.real A

def Extract_l (T : α → α) (μ ρ : Measure α) : Prop :=
  ∀ A : Set α, MeasurableSet A → ρ.real A = 2*μ.real A - μ.real (T ⁻¹' A)

def Geometric_l (T : α → α) (μ ρ : Measure α) : Prop :=
  ∀ A : Set α, MeasurableSet A →
    HasSum (fun n : ℕ => (1/2 : ℝ)^(n+1) * ρ.real ((T^[n]) ⁻¹' A)) (μ.real A)

omit [MeasurableSpace α] in
theorem preimage_right_l (T : α → α) (n : ℕ) (A : Set α) :
    T ⁻¹' ((T^[n]) ⁻¹' A) = (T^[n+1]) ⁻¹' A := by
  ext x
  exact Iff.rfl

omit [MeasurableSpace α] in
theorem preimage_left_l (T : α → α) (n : ℕ) (A : Set α) :
    (T^[n]) ⁻¹' (T ⁻¹' A) = (T^[n+1]) ⁻¹' A := by
  ext x
  simp only [Set.mem_preimage,Function.iterate_succ_apply']

theorem Extract_l.finite_l (e : Extract_l T μ ρ) (m : Measurable T)
    (A : Set α) (a : MeasurableSet A) (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/2 : ℝ)^(j+1) * ρ.real ((T^[j]) ⁻¹' A)) =
      μ.real A - (1/2 : ℝ)^n * μ.real ((T^[n]) ⁻¹' A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,e _ ((m.iterate n) a),preimage_right_l,pow_succ]
    ring

theorem Extract_l.geometric_l [IsProbabilityMeasure μ] (e : Extract_l T μ ρ)
    (m : Measurable T) : Geometric_l T μ ρ := by
  intro A a
  let s n := (1/2 : ℝ)^n * μ.real ((T^[n]) ⁻¹' A)
  have lo n : 0 ≤ s n := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hi n : s n ≤ (1/2 : ℝ)^n :=
    mul_le_of_le_one_right (by positivity) measureReal_le_one
  have conv : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) lo hi
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg) _).mpr
  have w := (tendsto_const_nhds (x := μ.real A)).sub conv
  rw [sub_zero] at w
  exact w.congr' (Eventually.of_forall fun n => (e.finite_l m A a n).symm)

theorem Geometric_l.extract_l (e : Geometric_l T μ ρ) (m : Measurable T) :
    Extract_l T μ ρ := by
  intro A a
  have h := (hasSum_nat_add_iff' 1).mpr (e A a)
  have u := (e _ (m a)).mul_left (1/2 : ℝ)
  have eq : (fun n : ℕ => 1/2 * ((1/2 : ℝ)^(n+1)*ρ.real ((T^[n]) ⁻¹' (T ⁻¹' A)))) =
      (fun n : ℕ => (1/2 : ℝ)^(n+1+1)*ρ.real ((T^[n+1]) ⁻¹' A)) := by
    funext i
    rw [preimage_left_l,pow_succ _ (i+1)]
    ring
  rw [eq] at u
  have t := h.unique u
  simp only [Finset.sum_range_one,Function.iterate_zero,Set.preimage_id_eq,id_eq,zero_add,pow_one] at t
  linarith

def base_l (T : α → α) (μ : Measure α) : Measure α := μ + μ - μ.map T

theorem Local_l.dom_l [IsProbabilityMeasure μ] (e : Local_l T μ) (m : Measurable T) :
    μ.map T ≤ μ + μ := by
  apply Measure.le_iff.mpr
  intro A v
  rw [Measure.map_apply m v,add_apply]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)).mp
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simpa only [measureReal_def,two_mul] using e A v

theorem Local_l.base_law_l [IsProbabilityMeasure μ] (e : Local_l T μ) (m : Measurable T) :
    IsProbabilityMeasure (base_l T μ) ∧ Extract_l T μ (base_l T μ) := by
  have dom := e.dom_l m
  have eq A (v : MeasurableSet A) :
      (base_l T μ) A = μ A + μ A - μ (T ⁻¹' A) := by
    rw [base_l,Measure.sub_apply v dom,Measure.map_apply m v,add_apply]
  constructor
  · apply isProbabilityMeasure_iff.mpr
    rw [eq _ MeasurableSet.univ,Set.preimage_univ,measure_univ]
    exact ENNReal.add_sub_cancel_right ENNReal.one_ne_top
  intro A v
  simp only [measureReal_def,eq A v,two_mul]
  rw [ENNReal.toReal_sub_of_le,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  · have z := Measure.le_iff.mp dom A v
    rwa [Measure.map_apply m v,add_apply] at z
  exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩

theorem Extract_l.local_l (e : Extract_l T μ ρ) : Local_l T μ := by
  intro A v
  have non : 0 ≤ ρ.real A := ENNReal.toReal_nonneg
  linarith [e A v]

theorem Extract_l.unique_l {θ : Measure α} [IsProbabilityMeasure ρ] [IsProbabilityMeasure θ]
    (e : Extract_l T μ ρ) (a : Extract_l T μ θ) : ρ = θ :=
  Measure.ext fun A v => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (measure_ne_top _ _)).mp ((e A v).trans (a A v).symm)

theorem geometric_iff_l (m : Measurable T) (μ : Measure α) [IsProbabilityMeasure μ] :
    Local_l T μ ↔ ∃! ρ : Measure α, IsProbabilityMeasure ρ ∧ Geometric_l T μ ρ := by
  constructor
  · intro e
    obtain ⟨h,v⟩ := e.base_law_l m
    refine ⟨_,⟨h,v.geometric_l m⟩,fun θ q => ?_⟩
    have := q.1
    exact (q.2.extract_l m).unique_l v
  rintro ⟨ρ,⟨_,w⟩,_⟩
  exact (w.extract_l m).local_l

abbrev Amount := {x : ℝ // 0 < x}

def twice_l (a : Amount) : Amount := ⟨2*a.val,mul_pos (by norm_num) a.property⟩

theorem measurable_twice_l : Measurable twice_l :=
  (measurable_subtypeVal.const_mul (2 : ℝ)).subtype_mk

/-- 仅在观察值属于 A 时交换，按观察金额归一化的平均增益。
被选中的是小信封时相对收益 1，被选中的是大信封时为 -1/2。 -/
def relative_l (μ : Measure Amount) (A : Set Amount) : ℝ :=
  μ.real A/2 - μ.real (twice_l ⁻¹' A)/4

theorem petersburg_l (μ : Measure Amount) [IsProbabilityMeasure μ] :
    (∀ A, MeasurableSet A → 0 ≤ relative_l μ A) ↔
    ∃! ρ : Measure Amount, IsProbabilityMeasure ρ ∧
      ∀ A, MeasurableSet A →
        HasSum (fun n : ℕ => (1/2 : ℝ)^(n+1) * ρ.real ((twice_l^[n]) ⁻¹' A)) (μ.real A) := by
  refine Iff.trans ?_ (geometric_iff_l measurable_twice_l μ)
  unfold relative_l Local_l
  constructor <;> intro a A v <;> linarith [a A v]

theorem base_earnings_l (μ : Measure Amount) (ρ : Measure Amount)
    (e : Geometric_l twice_l μ ρ) (A : Set Amount) (a : MeasurableSet A) :
    relative_l μ A = ρ.real A/4 := by
  unfold relative_l
  linarith [e.extract_l measurable_twice_l A a]

end
end YesMetaZFC.Envelopes
