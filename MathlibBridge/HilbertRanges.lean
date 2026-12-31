import HilbertRealization

/-! # 通常次序收敛于零的级数在同一个闭截面上实现连续像 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

variable {E : Type} [NormedAddCommGroup E]

def sums (a : ℕ → E) (f : Baire) (n : ℕ) := ∑ i ∈ Finset.range n, a (f i)
def SumRange (a : ℕ → E) := {y | ∃ π : Equiv.Perm ℕ, Tendsto (sums a π) atTop (𝓝 y)}
def NullSum (a : ℕ → E) := Tendsto (sums a id) atTop (𝓝 0)

theorem ordinary_iff (a : ℕ → E) (y : E) :
    y ∈ SumRange a ↔ ∃ f : Baire, Function.Bijective f ∧ Tendsto (sums a f) atTop (𝓝 y) := by
  exact ⟨fun ⟨π,h⟩ => ⟨π,π.bijective,h⟩,fun ⟨f,b,h⟩ => ⟨Equiv.ofBijective f b,h⟩⟩

theorem partial_eq (v : Bank) (b : ℕ ≃ Entry) (π : Equiv.Perm ℕ) :
    sums (entries v ∘ b) π = fun n => ledger v (selected (b ∘ π) n) := by
  funext n
  rw [ledger,selected,Finset.sum_image (b.injective.comp π.injective).injOn]
  rfl

theorem align (v : Bank) (b : ℕ ≃ Entry) :
    SumRange (entries v ∘ b) = {y | ∃ π, Settles v π y} := by
  ext y
  constructor
  · rintro ⟨π,h⟩
    exact ⟨_,b.bijective.comp π.bijective,by rw [← partial_eq]; exact h⟩
  rintro ⟨f,p,t⟩
  let π := (Equiv.ofBijective f p).trans b.symm
  have eq : b ∘ π = f := funext fun i => b.apply_symm_apply (f i)
  exact ⟨π,by rw [partial_eq,eq]; exact t⟩

theorem choose_series {v : Bank} (h : Bounded v) :
    ∃ a : ℕ → Room, NullSum a ∧ SumRange a = {y | ∃ π, Settles v π y} := by
  obtain ⟨π,b,t⟩ := origin h
  let e := Equiv.ofBijective π b
  refine ⟨entries v ∘ e,?_,align v e⟩
  change Tendsto (sums (entries v ∘ e) (Equiv.refl ℕ)) atTop (𝓝 0)
  rw [partial_eq]
  exact t

theorem closed_slice : IsClosed {y : Room | Slice y} := by
  simp only [Slice,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_eq privatePart.continuous continuous_const).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun d => isClosed_eq
      ((gate (d,0)).continuous.comp publicPart.continuous) continuous_const
  exact isClosed_iInter fun d => isClosed_eq
    ((gate (d,2)).continuous.comp publicPart.continuous) continuous_const

theorem slice_image {F : Baire → Baire} (c : Continuous F) :
    ∃ a : ℕ → Room, NullSum a ∧ SumRange a ∩ {y | Slice y} = target '' Set.range F := by
  obtain ⟨a,z,k⟩ := choose_series (book F).bound
  exact ⟨a,z,by rw [k]; exact affine_read c⟩

theorem slice_pull {a : ℕ → Room} {D : Set Baire}
    (eq : SumRange a ∩ {y | Slice y} = target '' D) :
    target ⁻¹' SumRange a = D := by
  ext x
  rw [Set.mem_preimage,← target_inj.mem_set_image (s := D),← eq,Set.mem_inter_iff]
  exact ⟨fun e => ⟨e,target_slice x⟩,And.left⟩

theorem distinct_means_not_summable {a : ℕ → E} {x : E} (h : NullSum a)
    (u : x ∈ SumRange a) (ne : x ≠ 0) : ¬Summable a := by
  rintro p
  obtain ⟨π,t⟩ := u
  have y := tendsto_nhds_unique p.hasSum.tendsto_sum_nat h
  have g := (π.hasSum_iff.mpr p.hasSum).tendsto_sum_nat
  exact ne ((tendsto_nhds_unique t g).trans y)

end
end YesMetaZFC.HilbertRange
