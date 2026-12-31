import PeakBanach
import AnalyticCodes
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Analysis.Real.Cardinality

/-! # 一个对所有解析集通用的平面查询

闭集的编码和对角化见 AnalyticCodes。在同一条 c₀ 级数上，
不同的选择对应不同的连续输入编码。
-/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

def bit_l (x : Input) (n : ℕ) : Bool :=
  let p := Nat.unpair (n / 2)
  let a := if n % 2 = 0 then x.1 p.1 else x.2 p.1
  decide (a = p.2)

theorem bit_cont_l : Continuous bit_l := by
  apply continuous_pi
  intro n
  let i := Nat.unpair (n/2)
  have c : Continuous (fun a : ℕ => decide (a = i.2)) := continuous_of_discreteTopology
  by_cases h : n % 2 = 0
  · have d : Continuous (fun x : Input => x.1 i.1) := (continuous_apply _).comp continuous_fst
    simpa only [bit_l,h,ite_true,i,Function.comp_def] using c.comp d
  have d : Continuous (fun x : Input => x.2 i.1) := (continuous_apply _).comp continuous_snd
  simpa only [bit_l,h,ite_false,i,Function.comp_def] using c.comp d

theorem bit_inj_l : Function.Injective bit_l := by
  intro x y eq
  apply Prod.ext
  · funext i
    let j := Nat.pair i (x.1 i)
    have w := congrFun eq (2 * j)
    simp [bit_l,show 2 * j / 2 = j by omega,j,Nat.unpair_pair] at w
    exact w.symm
  funext i
  let j := Nat.pair i (x.2 i)
  have w := congrFun eq (2 * j + 1)
  simp [bit_l,show (2*j + 1) / 2 = j by omega,j,Nat.unpair_pair] at w
  exact w.symm

theorem real_input_l : ∃ f : Input → ℝ, Continuous f ∧
    Function.Injective f ∧ ∀ p, f p ∈ Set.Icc (0:ℝ) 1 := by
  have unc : ¬ (Set.Icc (0:ℝ) 1).Countable := by
    intro h
    apply Cardinal.aleph0_lt_continuum.{0}.not_ge
    rw [← Cardinal.mk_Icc_real (show (0:ℝ)<1 from zero_lt_one)]
    exact Cardinal.mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr h)
  obtain ⟨g,rng,cont,inj⟩ := isClosed_Icc.exists_nat_bool_injection_of_not_countable unc
  exact ⟨g ∘ bit_l,cont.comp bit_cont_l,inj.comp bit_inj_l,fun p => rng ⟨bit_l p,rfl⟩⟩

theorem arc_continuous_l : Continuous arcPoint_l :=
  (continuous_const.mul continuousX_l).prodMk (continuous_const.mul continuousY_l)

def RationalNull_l (a : ℕ → CZero) : Prop :=
  (∀ n, (Function.support (value_l (a n))).Finite) ∧
    (∀ n i, ∃ q : ℚ, (q : ℝ) = a n i) ∧ Tendsto a atTop (𝓝 0)

def ReducesAll_l (D : Set (ℝ × ℝ)) : Prop :=
  ∀ A : Set Baire, AnalyticSet A → ∃ g : Baire → ℝ,
    Continuous g ∧ Function.Injective g ∧ (∀ x, g x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ x, arcPoint_l (g x) ∈ D ↔ x ∈ A

/-- 单条级数，固定两坐标，任意解析集均可沿圆弧连续、一一地归约到可达投影。
    投影在整个平面上非 Borel。 -/
theorem universal_arc_l :
    ∃ a : ℕ → CZero, RationalNull_l a ∧ BanachSum_l a 2 = {0} ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, planar_l t ∈ CoordSum_l a 3) ∧
      ReducesAll_l (projection_l '' BanachSum_l a 3) ∧
      ¬ MeasurableSet (projection_l '' BanachSum_l a 3) := by
  obtain ⟨U,hU,h⟩ := universal_analytic_l
  obtain ⟨f,c,i,r⟩ := real_input_l
  have sub : f '' U ⊆ Set.Icc (0:ℝ) 1 := by
    rintro _ ⟨p,_,rfl⟩
    exact r p
  obtain ⟨a,fin,rat,tiny,z,hit⟩ := banach_arc_l (hU.image_of_continuous c)
    isClosed_Icc sub (Set.Subset.refl _)
  let D := projection_l '' BanachSum_l a 3
  have key (p : Input) : arcPoint_l (f p) ∈ D ↔ p ∈ U := by
    rw [show D = _ from rfl,(hit _ (r p)).1]
    exact i.mem_set_image
  refine ⟨a,⟨fin,rat,tiny⟩,z,fun t w => (hit t w).2.2.mpr w,?_,?_⟩
  · intro A ana
    obtain ⟨s,v⟩ := h A ana
    exact ⟨fun x => f (s,x),c.comp (continuous_const.prodMk continuous_id),
      fun _ _ e => (Prod.mk.inj (i e)).2,fun x => r (s,x),fun x => (key _).trans (v x)⟩
  intro b
  apply diagonal_l h
  have eq : (arcPoint_l ∘ f) ⁻¹' D = U := Set.ext key
  rw [← eq]
  exact b.preimage (arc_continuous_l.comp c).measurable

end
end YesMetaZFC.PeakLimits
