import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Transfer

/-! # Velleman 问题，有序实数部分和的表述

独立下游文件。只用按自然数前缀求和的 Tendsto，不用无条件求和。
-/
open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

noncomputable def ofRat_l (a : ℕ → ℚ) (n : ℕ) : ℝ := a n
def Ordered_l (a : ℕ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 L)
def Converges_l (a : ℕ → ℝ) : Prop := ∃ L, Ordered_l a L
def Preserving_l (f : ℕ → ℕ) : Prop :=
  ∀ a : ℕ → ℝ, Converges_l a → Converges_l (a ∘ f)
def Lambda_l (f : ℕ → ℕ) : Prop :=
  Function.Bijective f ∧ Preserving_l f ∧
    ∃ a : ℕ → ℝ, ¬ Converges_l a ∧ Converges_l (a ∘ f)
def Range_l (a : ℕ → ℝ) : Set ℝ :=
  {L | ∃ f, Lambda_l f ∧ Ordered_l (a ∘ f) L}

theorem partial_l (a : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ofRat_l a i = ((Arrival.total_l a n : ℚ) : ℝ) := by
  induction n with
  | zero => simp [Arrival.total_l]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Arrival.total_l]
    change _ + (a n : ℝ) = ((Arrival.total_l a n + a n : ℚ) : ℝ)
    rw [Rat.cast_add]

theorem metric_l (x y e : ℚ) :
    Near_l e (x-y) ↔ dist (x : ℝ) (y : ℝ) ≤ (e : ℝ) := by
  rw [Real.dist_eq,abs_le,← Rat.cast_sub,← Rat.cast_neg,Rat.cast_le,Rat.cast_le]
  unfold Near_l
  exact ⟨fun h => ⟨neg_le.mp h.2,h.1⟩,fun h => ⟨h.2,neg_le.mpr h.1⟩⟩

theorem lift_iff_l (a : ℕ → ℚ) :
    Cauchy_l (Arrival.total_l a) ↔ Converges_l (ofRat_l a) := by
  let P := fun n => ∑ i ∈ Finset.range n, ofRat_l a i
  have eq n : P n = ((Arrival.total_l a n : ℚ) : ℝ) := partial_l a n
  constructor
  · intro c
    apply cauchySeq_tendsto_of_complete (u := P)
    apply Metric.cauchySeq_iff'.mpr
    intro ε p
    obtain ⟨d,v,w⟩ := exists_rat_btwn p
    obtain ⟨b,h⟩ := c d (Rat.cast_pos.mp v)
    refine ⟨b,fun n l => lt_of_le_of_lt ?_ w⟩
    rw [eq,eq]
    exact (metric_l _ _ _).mp (h b n (le_refl _) l)
  · rintro ⟨L,h⟩ ε p
    have r : Tendsto P atTop (𝓝 L) := h
    obtain ⟨b,u⟩ := Metric.cauchySeq_iff.mp r.cauchySeq (ε : ℝ) (Rat.cast_pos.mpr p)
    refine ⟨b,fun i j l w => (metric_l _ _ _).mpr ?_⟩
    rw [← eq,← eq]
    exact le_of_lt (u j (le_trans l w) i l)

theorem vanishes_l {a : ℕ → ℚ} (h : Vanish_l (Arrival.total_l a)) :
    Ordered_l (ofRat_l a) 0 := by
  apply Metric.tendsto_atTop.mpr
  intro ε p
  obtain ⟨d,v,w⟩ := exists_rat_btwn p
  obtain ⟨b,u⟩ := h d (Rat.cast_pos.mp v)
  refine ⟨b,fun n l => lt_of_le_of_lt ?_ w⟩
  rw [partial_l]
  simpa using (metric_l _ 0 d).mp (by rw [sub_zero]; exact u n l :
    Near_l d (Arrival.total_l a n-0))

theorem test_l {f : ℕ → ℕ} (h : Preserving_l f) : Preserves_l f := by
  intro a u
  exact (lift_iff_l (a ∘ f)).mpr (h _ ((lift_iff_l a).mp u))

theorem real_total_l (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a i = Arrival.total_l a n := by
  induction n with
  | zero => simp [Arrival.total_l]
  | succ n ih => rw [Finset.sum_range_succ,ih,Arrival.total_l]

theorem real_limit_l (a : ℕ → ℝ) (L : ℝ) :
    Ordered_l a L ↔ Arrival.Limit_l (Arrival.total_l a) L := by
  unfold Ordered_l Arrival.Limit_l
  rw [Metric.tendsto_atTop]
  simp only [real_total_l,Real.dist_eq,abs_lt]
  constructor
  · intro h ε p
    obtain ⟨b,u⟩ := h ε p
    refine ⟨b,fun n l => ?_⟩
    have t := u n l
    constructor <;> linarith
  intro h ε p
  obtain ⟨b,u⟩ := h ε p
  refine ⟨b,fun n l => ?_⟩
  have t := u n l
  constructor <;> linarith

theorem real_shrink_l : Arrival.Shrink_l ℝ :=
  fun ε p => ⟨ε/4,by linarith,by linarith⟩

theorem sync_preserves_l {g p q : Plan} (h : Layout_l g p q) :
    Preserving_l (sync_l p q) := by
  rintro x ⟨L,u⟩
  exact ⟨L,(real_limit_l _ _).mpr (h.preserves_l real_shrink_l ((real_limit_l x L).mp u))⟩

/-- 该原级数在实数上发散，有一份保持所有收敛实级数的排列将其修到 0，
且对任何这样的排列，可达的实数和集恰为单点 {0}。 -/
theorem velleman_real_l :
    ∃ a : ℕ → ℝ, ¬ Converges_l a ∧ Range_l a = {0} := by
  obtain ⟨U,g,start,large,small,rough⟩ := rough_path_l
  obtain ⟨p,q,layout⟩ := layout_l start
  obtain ⟨a,copy⟩ := layout.pair_l.copy_l U
  have bad : ¬ Converges_l (ofRat_l a) :=
    fun c => diverges_l layout large copy ((lift_iff_l a).mpr c)
  have zero : Ordered_l (ofRat_l a ∘ sync_l p q) 0 :=
    vanishes_l (a := a ∘ sync_l p q) (cancels_l copy small)
  have fixes : Lambda_l (sync_l p q) :=
    ⟨layout.pair_l.full_l,sync_preserves_l layout,ofRat_l a,bad,0,zero⟩
  refine ⟨ofRat_l a,bad,Set.ext fun L => ?_⟩
  constructor
  · rintro ⟨f,⟨full,ok,_⟩,sums⟩
    have b := (preservation_l full).mp (test_l ok)
    have c := (lift_iff_l (a ∘ f)).mpr ⟨L,sums⟩
    have z : Ordered_l (ofRat_l a ∘ f) 0 :=
      vanishes_l (a := a ∘ f) (only_zero_l rough layout.pair_l copy full b c)
    exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique sums z)
  intro e
  rw [Set.mem_singleton_iff] at e
  subst L
  exact ⟨sync_l p q,fixes,zero⟩

end YesMetaZFC.VellemanReal
