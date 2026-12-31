import LineSection

/-! # 整个三段和集可以解析完全，且一条固定直线已经足够 -/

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

def UniversalLine_l (D : Set CZero) : Prop :=
  ∀ W : Set Baire, AnalyticSet W → ∃ g : Baire → ℝ,
    Continuous g ∧ Function.Injective g ∧ (∀ x, g x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ x, linePoint_l (g x) ∈ D ↔ x ∈ W

theorem complete_line_l :
    ∃ a : ℕ → CZero, RationalNull_l a ∧ BanachSum_l a 2 = {0} ∧
      linePoint_l ⁻¹' CoordSum_l a 3 = Set.Icc (0:ℝ) 1 ∧
      AnalyticSet (BanachSum_l a 3) ∧ UniversalLine_l (BanachSum_l a 3) ∧
      ¬ MeasurableSet (linePoint_l ⁻¹' BanachSum_l a 3) ∧
      ¬ @MeasurableSet CZero (borel CZero) (BanachSum_l a 3) := by
  obtain ⟨U,hU,h⟩ := universal_analytic_l
  obtain ⟨F,v,inj,unit⟩ := real_input_l
  have sub : F '' U ⊆ Set.Icc (0:ℝ) 1 := by
    rintro _ ⟨p,_,rfl⟩
    exact unit p
  obtain ⟨a,rat,z,j,k⟩ := analytic_line_l (hU.image_of_continuous v) sub
  have key (p : Input) : linePoint_l (F p) ∈ BanachSum_l a 3 ↔ p ∈ U := by
    rw [← Set.mem_preimage,j]
    exact inj.mem_set_image
  have n : ¬ MeasurableSet (linePoint_l ⁻¹' BanachSum_l a 3) := by
    rw [j]
    intro b
    apply diagonal_l h
    rw [← inj.preimage_image U]
    exact b.preimage v.measurable
  refine ⟨a,rat,z,k,sum_analytic_l a 3,?_,n,?_⟩
  · intro W ana
    obtain ⟨r,e⟩ := h W ana
    exact ⟨fun x => F (r,x),v.comp (continuous_const.prodMk continuous_id),
      fun _ _ l => (Prod.mk.inj (inj l)).2,fun x => unit (r,x),fun x => (key _).trans (e x)⟩
  let _ : MeasurableSpace CZero := borel CZero
  have : BorelSpace CZero := ⟨rfl⟩
  intro b
  exact n (b.preimage line_continuous_l.measurable)

end
end YesMetaZFC.PeakLimits
