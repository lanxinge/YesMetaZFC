import LineRecover

/-! # 同一直线截得任意解析集与整个闭区间 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

variable {s : ℕ → ℝ} {c : Codes} {f p w : Plan} {t : ℝ} {A : Set ℝ}
  {i j d n k : ℕ}

def linePoint_l (t : ℝ) : CZero := lift_l (line_l t) (line_vanish_l t)

theorem affine_l (t : ℝ) :
    linePoint_l t = linePoint_l 0 + t • (linePoint_l 1 - linePoint_l 0) := by
  apply DFunLike.ext
  intro i
  change line_l t i = line_l 0 i + t * (line_l 1 i - line_l 0 i)
  match i with
  | .inl 0 | .inl 1 | .inl (_+2) | .inr (_,_) => simp [line_l,page_l,mul_comm]

theorem line_continuous_l : Continuous linePoint_l := by
  have e : linePoint_l = fun t => linePoint_l 0 + t • (linePoint_l 1 - linePoint_l 0) :=
    funext affine_l
  rw [e]
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem line_injective_l : Function.Injective linePoint_l := by
  intro x y e
  have z : 2*x = 2*y := congrArg (fun v : CZero => v second) e
  linarith

theorem LineSource_l.shadow_iff_l (src : LineSource_l A s c) (t : ℝ) :
    (∃ f, Good_l 3 f ∧ Weak_l (read_l (lineTable_l s c) f) (line_l t)) ↔ t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨?_,src.coordinate_l⟩
  rintro ⟨f,q,v⟩
  let R := returns_l q
  let X (n : ℕ) := read_l (lineTable_l s c) f (R n).time first
  let Y (n : ℕ) := read_l (lineTable_l s c) f (R n).time second
  have limit₁ : Tendsto X atTop (𝓝 2) := by
    simpa only [X,Function.comp_def,line_l,first,page_l,mul_one] using
      (v first).comp (late_returns_l R)
  have limit₂ : Tendsto Y atTop (𝓝 (2*t)) := (v second).comp (late_returns_l R)
  have bounds (n : ℕ) : X n-2 ≤ Y n ∧ Y n ≤ 2+(2-X n) := by
    have r := abs_le.mp (src.residue_l (R n) q.1)
    change -(2-X n) ≤ Y n - _ ∧ Y n - _ ≤ 2-X n at r
    have l := src.band (owner_l (R n).a)
    have u := src.band (owner_l (R n).e)
    constructor <;> linarith [l.1,l.2,u.1,u.2]
  have a : (2:ℝ)-2 ≤ 2*t := le_of_tendsto_of_tendsto
    (limit₁.sub tendsto_const_nhds) limit₂ (Eventually.of_forall fun n => (bounds n).1)
  have b : 2*t ≤ 2+(2-(2:ℝ)) := le_of_tendsto_of_tendsto limit₂
    (tendsto_const_nhds.add (tendsto_const_nhds.sub limit₁))
      (Eventually.of_forall fun n => (bounds n).2)
  constructor <;> linarith

/-- 一条固定仿射直线在按范数和按坐标的全部和集中，分别截得 A 和单位闭区间。
    所有隐藏坐标的目标都预先指定为零，不含二次投影。 -/
theorem analytic_line_l (ana : AnalyticSet A) (unit : A ⊆ Set.Icc (0:ℝ) 1) :
    ∃ a : ℕ → CZero, RationalNull_l a ∧ BanachSum_l a 2 = {0} ∧
      linePoint_l ⁻¹' BanachSum_l a 3 = A ∧
      linePoint_l ⁻¹' CoordSum_l a 3 = Set.Icc (0:ℝ) 1 := by
  obtain ⟨s,c,src,rat⟩ := line_sample_l ana unit
  have fine := src.line_fine_l rat
  let v := series_l (lineTable_l s c)
  let a n := lift_l (v n) (finite_vanish_l (fine.finite n))
  refine ⟨a,⟨?_,fine.rat,(norm_limit_l (F := a) (x := 0)).mpr fine.small⟩,?_,?_,?_⟩
  · intro n
    obtain ⟨S,h⟩ := fine.finite n
    exact S.finite_toSet.subset fun i ne => Classical.byContradiction fun no => ne (h i no)
  · apply Set.ext
    intro x
    rw [banach_eq_l,Set.mem_singleton_iff]
    change (∃ f, Good_l 2 f ∧ Uniform_l (partial_l v f) (value_l x)) ↔ x = 0
    rw [src.only_zero_l]
    exact ⟨fun e => DFunLike.ext _ _ (congrFun e),fun e => by subst x; rfl⟩
  · ext t
    rw [Set.mem_preimage,banach_eq_l]
    exact src.iff_l t
  ext t
  rw [Set.mem_preimage,coord_eq_l]
  exact src.shadow_iff_l t

end
end YesMetaZFC.PeakLimits
