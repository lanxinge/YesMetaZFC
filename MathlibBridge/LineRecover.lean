import LineReturn

/-! # 主导编号的极限确定直线上的点 -/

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

theorem LineSource_l.residue_l (src : LineSource_l A s c)
    (R : Return_l f n) (q : Function.Bijective f) :
    |read_l (lineTable_l s c) f R.time second -
      (s (owner_l R.a) + s (owner_l R.e))| ≤ 2-read_l (lineTable_l s c) f R.time first := by
  rw [R.read_lims_l q,R.read_lims_l q]
  simp only [first_amount_l,second_amount_l]
  have pos j := (amount_bounds_l j).1
  have small j := (amount_bounds_l j).2
  have lost j := mul_le_of_le_one_right (sub_nonneg.mpr (small j)) (src.band (owner_l j)).2
  have le j := mul_le_of_le_one_left (src.band (owner_l j)).1 (small j)
  have neg := mul_le_of_le_one_right (pos R.b) (src.band (owner_l R.b)).2
  have p := mul_nonneg (pos R.b) (src.band (owner_l R.b)).1
  rw [abs_le]
  constructor
  · linarith [lost R.a,lost R.e]
  linarith [le R.a,le R.e,small R.a,small R.e,pos R.b]

theorem LineSource_l.necessary_l (src : LineSource_l A s c) (q : Good_l 3 f)
    (u : Uniform_l (read_l (lineTable_l s c) f) (line_l t)) : t ∈ A := by
  let R := returns_l q
  obtain ⟨w,l,r⟩ := same_word_l R q u
  obtain ⟨a,b⟩ := return_high_l R
  obtain ⟨z,h,x,y⟩ := src.recover _ _ w a b l r
  have v := uniform_weak_l u
  have limit₁ : Tendsto (fun n => read_l (lineTable_l s c) f (R n).time first)
      atTop (𝓝 2) := by
    simpa only [Function.comp_def,line_l,first,page_l,mul_one] using
      (v first).comp (late_returns_l R)
  have limit₂ : Tendsto (fun n => read_l (lineTable_l s c) f (R n).time second)
      atTop (𝓝 (2*t)) := (v second).comp (late_returns_l R)
  have le : |2*t-(z+z)| ≤ 2-(2:ℝ) := le_of_tendsto_of_tendsto
    (limit₂.sub (x.add y)).abs (tendsto_const_nhds.sub limit₁)
      (Eventually.of_forall fun n => src.residue_l (R n) q.1)
  rw [abs_le] at le
  rwa [show t = z by linarith]

theorem LineSource_l.iff_l (src : LineSource_l A s c) (t : ℝ) :
    (∃ f, Good_l 3 f ∧ Uniform_l (read_l (lineTable_l s c) f) (line_l t)) ↔ t ∈ A :=
  ⟨fun ⟨_,q,u⟩ => src.necessary_l q u,src.attain_l⟩

end
end YesMetaZFC.PeakLimits
