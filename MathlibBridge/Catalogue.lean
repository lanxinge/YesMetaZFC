import LargeBlocks

/-! # 同一对正负项列表的三种发散初始顺序 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

variable {x : ℕ → ℝ}

theorem Supply_l.no_sum_l (u : Supply_l x) : ¬ Summable x := by
  intro yes
  have h : Tendsto (sums_l x) atTop (𝓝 (∑' i, x i)) := yes.hasSum.tendsto_sum_nat
  obtain ⟨C,w⟩ := h.bddAbove_range
  obtain ⟨n,v⟩ := u.high C
  exact v.not_ge (w (Set.mem_range_self n))

theorem Supply_l.bad_l (u : Supply_l x) : ¬ Converges_l x := by
  rintro ⟨L,v⟩
  exact u.no_sum_l ⟨L,(hasSum_iff_tendsto_nat_of_nonneg u.pos _).mpr v⟩

theorem Supply_l.empty_l (u : Supply_l x) : Range_l x = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro L ⟨f,⟨πf,_,_⟩,v⟩
  have t : Summable (x ∘ f) :=
    ⟨L,(hasSum_iff_tendsto_nat_of_nonneg (fun _ => u.pos _) _).mpr v⟩
  exact u.no_sum_l ((Equiv.ofBijective f πf).summable_iff.mp t)

def Occurs_l (x : ℕ → ℝ) (S : Set ℝ) : Prop :=
  ∃ f, OrderedShuffle_l f ∧ ¬ Converges_l (x ∘ f) ∧ Range_l (x ∘ f) = S

theorem three_outcomes_l (u : Supply_l x) :
    Occurs_l (paired_l x x) ∅ ∧ Occurs_l (paired_l x x) {0} ∧
    Occurs_l (paired_l x x) Set.univ := by
  refine ⟨?_,?_,?_⟩
  · rw [← u.empty_l]
    exact universal_divergent_l u u u.null u.bad_l
  · obtain ⟨a,bad,v⟩ := velleman_real_l
    have m : (0 : ℝ) ∈ Range_l a := by rw [v]; exact Set.mem_singleton _
    obtain ⟨f,⟨πf,_,_⟩,h⟩ := m
    have null := permuted_terms_l (a := a) (L := 0) πf h
    rw [← v]
    exact universal_divergent_l u u null bad
  obtain ⟨f,q,v,_,_,all⟩ := one_two_three_l u
  refine ⟨f,q,v,?_⟩
  rw [ordered_fixed_l v]
  exact Set.eq_univ_of_forall fun L => ⟨3,by rw [all]; exact Set.mem_univ L⟩

/-- 同一个正负列表的可达和集族，精确等于所有趋零项的发散实级数
在全体 λ-置换下的可达和集族。 -/
theorem same_catalogue_l (u : Supply_l x) :
    {S | Occurs_l (paired_l x x) S} =
      {S : Set ℝ | ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ¬ Converges_l a ∧ Range_l a = S} := by
  apply Set.ext
  intro S
  constructor
  · rintro ⟨f,q,v,rfl⟩
    refine ⟨_,?_,v,rfl⟩
    have sub : Tendsto f atTop atTop := by
      simpa only [Nat.cofinite_eq_atTop] using q.perm.1.tendsto_cofinite
    have pair : Tendsto (paired_l x x) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.mpr
      intro ε pe
      obtain ⟨m,h⟩ := Metric.tendsto_atTop.mp u.null _ pe
      refine ⟨2*m,fun n l => ?_⟩
      have y := h (n/2) (by omega)
      unfold paired_l
      split
      · exact y
      simpa only [Real.dist_eq,sub_zero,abs_neg] using y
    exact pair.comp sub
  rintro ⟨a,zero,bad,rfl⟩
  exact universal_divergent_l u u zero bad

end YesMetaZFC.VellemanReal
