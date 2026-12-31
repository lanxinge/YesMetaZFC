import Growing

/-! # 由可预留子列推出实数重排定理与逐步增长的区间数分界 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

open Urn Arrival

variable {a : ℕ → ℝ} {L : ℝ} {b : Plan}

theorem absolute_identity_l (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖a i‖ =
      2 * mass_l a (fun i => 0 ≤ a i) n - total_l a n := by
  induction n with
  | zero => simp [mass_l,total_l]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,mass_next_l,total_l,Real.norm_eq_abs]
    by_cases p : 0 ≤ a n
    · rw [ite_eq_left p,abs_of_nonneg p]
      linarith
    rw [ite_eq_right p,abs_of_neg (not_le.mp p)]
    linarith

theorem unbounded_pos_l (s : Ordered_l a L) (cond : ¬ Summable a) :
    Unlimited_l a (fun i => 0 ≤ a i) := by
  intro c
  by_contra! no
  have ts : Tendsto (total_l a) atTop (𝓝 L) := by
    simpa only [Ordered_l,real_total_l] using s
  obtain ⟨d,h⟩ := ts.bddBelow_range
  apply cond
  apply Summable.of_norm
  apply summable_of_sum_range_le (c := 2*c-d) (fun _ => norm_nonneg _)
  intro n
  rw [absolute_identity_l]
  have v : d ≤ total_l a n := h (Set.mem_range_self n)
  linarith [no n]

theorem pos_available_l (s : Ordered_l a L) (cond : ¬ Summable a) :
    ∃ b, Available_l b a := by
  let D i := 0 ≤ a i
  have unb : Unlimited_l a D := unbounded_pos_l s cond
  have neg (k : ℕ) : ∃ i, k ≤ i ∧ ¬ D i := by
    by_contra! h
    have ts : Tendsto (total_l a) atTop (𝓝 L) := by
      simpa only [Ordered_l,real_total_l] using s
    obtain ⟨d,w⟩ := ts.bddAbove_range
    have pos : Positive_l a D := fun _ y => y
    have high : total_l a k ≤ d := w (Set.mem_range_self k)
    obtain ⟨n,larger⟩ := unb (mass_l a D k + d - total_l a k)
    rcases le_total n k with v|v
    · linarith [pos.le_l v]
    have e : mass_l a D n - total_l a n = mass_l a D k - total_l a k := by
      clear larger
      induction v with
      | refl => rfl
      | @step n l ih =>
        rw [mass_next_l,ite_eq_left (h n l),total_l]
        linarith
    have upper : total_l a n ≤ d := w (Set.mem_range_self n)
    linarith
  have enough (m : ℕ) : ∃ n, m ≤ tally_l (fun i => ¬ D i) n := by
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨n,p⟩ := ih
      obtain ⟨i,q,y⟩ := neg n
      exact ⟨i+1,Nat.lt_of_le_of_lt (p.trans (tally_bound_l _ q))
        (tally_lt_l (P := fun i => ¬ D i) y (Nat.lt_succ_self _))⟩
  choose b good using enough
  refine ⟨b,D,fun n => ?_,fun _ y => y,unb⟩
  have t := tally_compl_l D (b n)
  have l := good n
  omega

theorem riemann_l (s : Ordered_l a L) (cond : ¬ Summable a) (T : ℝ) :
    T ∈ FreeSums_l a := by
  have conv := (real_limit_l _ _).mp s
  rcases lt_trichotomy T L with l | e | l
  · obtain ⟨b,free⟩ := pos_available_l s cond
    obtain ⟨f,πf,g⟩ := free.down_l real_shrink_l conv l
    exact ⟨f,πf.1,(real_limit_l _ _).mpr g⟩
  · subst T
    exact ⟨id,Function.bijective_id,s⟩
  have neg : ¬ Summable (fun i => -a i) := by
    intro h
    apply cond
    simpa only [neg_neg] using h.neg
  obtain ⟨b,free⟩ := pos_available_l ((real_limit_l _ _).mpr conv.neg_l) neg
  obtain ⟨f,πf,g⟩ := up_l free real_shrink_l conv l
  exact ⟨f,πf.1,(real_limit_l _ _).mpr g⟩

theorem free_univ_l (bad : ¬ Converges_l a) (has : (FreeSums_l a).Nonempty) :
    FreeSums_l a = Set.univ := by
  obtain ⟨L,σ,p,s⟩ := has
  have cond : ¬ Summable (a ∘ σ) := by
    intro h
    have g : Summable a := (Equiv.ofBijective σ p).summable_iff.mp h
    exact bad ⟨_,g.hasSum.tendsto_sum_nat⟩
  apply Set.eq_univ_of_forall
  intro T
  obtain ⟨f,q,h⟩ := riemann_l (a := a ∘ σ) (L := L) s cond T
  exact ⟨σ ∘ f,p.comp q,h⟩

theorem growing_real_l (bad : ¬ Converges_l a) (has : (FreeSums_l a).Nonempty)
    (room : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b) : AllowedSums_l b a = Set.univ :=
  (full_range_l room esc a).trans (free_univ_l bad has)

def FixedSums_l (a : ℕ → ℝ) : Set ℝ :=
  {L | ∃ K : ℕ, L ∈ AllowedSums_l (fun _ => K) a}

theorem fixed_subset_l (a : ℕ → ℝ) : Range_l a ⊆ FixedSums_l a := by
  rintro L ⟨f,⟨p,u,_⟩,s⟩
  obtain ⟨K,h⟩ := ((preservation_l p).mp (test_l u)).runs_l
  exact ⟨K,f,p,h,s⟩

/-- 初始为零的下游有理项见证具有更强的唯一性。
只需要区间数有某个固定有限上界。 -/
theorem collapse_l :
    ∃ a : ℕ → ℝ, ¬ Converges_l a ∧ Range_l a = {0} ∧ FixedSums_l a = {0} := by
  obtain ⟨U,g,start,large,small,rough⟩ := rough_path_l
  obtain ⟨p,q,layout⟩ := layout_l start
  obtain ⟨a,copy⟩ := layout.pair_l.copy_l U
  have bad : ¬ Converges_l (ofRat_l a) :=
    fun c => diverges_l layout large copy ((lift_iff_l a).mpr c)
  have zero : Ordered_l (ofRat_l a ∘ sync_l p q) 0 :=
    vanishes_l (a := a ∘ sync_l p q) (cancels_l copy small)
  have att : (0 : ℝ) ∈ Range_l (ofRat_l a) :=
    ⟨sync_l p q,⟨layout.pair_l.full_l,sync_preserves_l layout,ofRat_l a,bad,0,zero⟩,zero⟩
  have sub : FixedSums_l (ofRat_l a) ⊆ ({0} : Set ℝ) := by
    rintro L ⟨K,f,full,u,s⟩
    have c := (lift_iff_l (a ∘ f)).mpr ⟨L,s⟩
    have z : Ordered_l (ofRat_l a ∘ f) 0 :=
      vanishes_l (a := a ∘ f) (only_zero_l rough layout.pair_l copy full u.bounded_l c)
    exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique s z)
  have lo := Set.singleton_subset_iff.mpr att
  have mid := fixed_subset_l (ofRat_l a)
  exact ⟨_,bad,Set.Subset.antisymm (mid.trans sub) lo,Set.Subset.antisymm sub (lo.trans mid)⟩

/-- 同一发散实级数，所有固定有限上限的可达和之并只有 0，
而任意一张趋于无穷的逐步上限都给出整条实线。 -/
theorem fixed_vs_growing_l :
    ∃ a : ℕ → ℝ, ¬ Converges_l a ∧ Range_l a = {0} ∧ FixedSums_l a = {0} ∧
      ∀ b : Plan, (∀ n, 1 ≤ b (n+1)) → Escapes_l b → AllowedSums_l b a = Set.univ := by
  obtain ⟨a,bad,exactRange,fixed⟩ := collapse_l
  have has : (FreeSums_l a).Nonempty := by
    have v : (0 : ℝ) ∈ FixedSums_l a := by rw [fixed]; exact Set.mem_singleton _
    obtain ⟨_,f,p,_,h⟩ := v
    exact ⟨0,f,p,h⟩
  exact ⟨a,bad,exactRange,fixed,fun _ room esc => growing_real_l bad has room esc⟩

end YesMetaZFC.VellemanReal
