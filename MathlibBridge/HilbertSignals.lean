import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # 可分离的独立均匀坐标与整数值函数 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

def size (k : ℕ) : ℕ := 4^(k+2)
instance sizeNeZero (k : ℕ) : NeZero (size k) := ⟨by unfold size; positivity⟩

abbrev Face (k : ℕ) := Fin (size k)
abbrev Ω := ∀ k, Face k
def law (k : ℕ) : Measure (Face k) := Measure.uniformOfFinset Finset.univ
instance lawProb (k : ℕ) : IsProbabilityMeasure (law k) := by
  refine ⟨?_⟩
  have b : (size k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne (size k))
  rw [law,Measure.uniformOfFinset_apply]
  simpa using ENNReal.div_self b (ENNReal.natCast_ne_top _)

def P : Measure Ω := Measure.infinitePi law
instance isProb : IsProbabilityMeasure P := by unfold P; infer_instance

abbrev Signal := SimpleFunc Ω ℝ
abbrev Energy := Lp ℝ 2 P

def get (k : ℕ) (ω : Ω) := ω k

theorem get_meas (k : ℕ) : Measurable (get k) := measurable_pi_apply k

theorem get_law (k : ℕ) : P.map (get k) = law k := Measure.infinitePi_map_eval law k

theorem get_indep : iIndepFun get P := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map get_meas]
  change P.map id = _
  simp only [Measure.map_id,get_law]
  rfl

theorem mem_energy (f : Signal) : MemLp f 2 P := by
  obtain ⟨b,h⟩ := (f.finite_range.image (fun y => ‖y‖)).bddAbove
  exact MemLp.of_bound f.measurable.aestronglyMeasurable b
    (Eventually.of_forall fun ω => h (Set.mem_image_of_mem _ (Set.mem_range_self ω)))

theorem integrable (f : Signal) : Integrable f P := (mem_energy f).integrable (by norm_num)

def expect : Signal →+ ℝ where
  toFun f := ∫ x, f x ∂P
  map_zero' := by change (∫ _ : Ω, (0:ℝ) ∂P) = 0; simp
  map_add' f g := integral_add (integrable f) (integrable g)

def constant (a : ℝ) := SimpleFunc.const Ω a
@[simp] theorem constant_at (r : ℝ) (ω : Ω) : constant r ω = r := rfl
@[simp] theorem expect_const (a : ℝ) : expect (constant a) = a := by
  change (∫ _ : Ω, a ∂P) = a
  simp

theorem expect_mono {f g : Signal} (h : ∀ x, f x ≤ g x) : expect f ≤ expect g :=
  integral_mono (integrable f) (integrable g) h

theorem expect_nonneg {f : Signal} (h : ∀ x, 0 ≤ f x) : 0 ≤ expect f :=
  integral_nonneg h

def embed : Signal →+ Energy where
  toFun f := (mem_energy f).toLp f
  map_zero' := by exact MemLp.toLp_zero (mem_energy 0)
  map_add' f g := by exact MemLp.toLp_add (mem_energy f) (mem_energy g)

theorem embed_eq (f : Signal) : ⇑(embed f) =ᵐ[P] f := (mem_energy f).coeFn_toLp

theorem sq_norm (f : Signal) : ‖embed f‖^2 = expect (f*f) := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_eq f] with x h
  simp only [h,Real.inner_apply]
  rfl

def centered : Signal →+ Energy where
  toFun f := embed f - Lp.const 2 P (expect f)
  map_zero' := by simp
  map_add' f g := by simp only [map_add]; abel

end
end YesMetaZFC.HilbertRange
