import BlockTests

/-! # 同时保持一族实级数指定和的精确分界

由任意指标类型能否为其编号的所有自然数函数族提供最终共同上界表述。
在 ZFC 中，这个条件等价于指标集的势严格小于经典无界数。
-/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

universe u
variable {ι : Type u} {b : Plan}

def AllBounded_l (ι : Type u) : Prop :=
  ∀ F : ι → Plan, ∃ g : Plan, ∀ j, ∀ᶠ n in atTop, F j n ≤ g n

def Transport_l (b : Plan) (ι : Type u) : Prop :=
  ∀ (σ : Plan), Function.Bijective σ → ∀ (a : ι → ℕ → ℝ) (L : ι → ℝ),
    (∀ j, Ordered_l (a j ∘ σ) (L j)) →
      ∃ f : Plan, Function.Bijective f ∧ Within_l b f ∧ ∀ j, Ordered_l (a j ∘ f) (L j)

def Obstruction_l (b : Plan) (ι : Type u) : Prop :=
  ∃ (σ : Plan) (a : ι → ℕ → ℝ), Function.Bijective σ ∧ (∀ j, Ordered_l (a j ∘ σ) 0) ∧
    ∀ f : Plan, Function.Bijective f → Within_l b f →
      ∃ j, ¬ BddAbove (Set.range (sums_l (a j ∘ f)))

theorem obstruction_l (loss : ¬ BoundedLoss_l b) (no : ¬ AllBounded_l ι) :
    Obstruction_l b ι := by
  unfold AllBounded_l at no
  rw [not_forall] at no
  obtain ⟨F,miss⟩ := no
  obtain ⟨T,σ,p,tests⟩ := test_family_l (ι := ι) loss
  obtain ⟨a,zero,forces⟩ := tests F
  refine ⟨σ,a,p,zero,fun f πf room => ?_⟩
  obtain ⟨G,v⟩ := forces f πf room
  have bad : ¬ ∀ j, ∀ᶠ n in atTop, F j n ≤ G n := fun h => miss ⟨G,h⟩
  obtain ⟨j,h⟩ := not_forall.mp bad
  refine ⟨j,?_⟩
  rintro ⟨d,r⟩
  obtain ⟨s,large⟩ := exists_nat_gt d
  apply h
  refine eventually_atTop.mpr ⟨s,fun n l => ?_⟩
  by_contra! w
  have high := v j n w.le
  have cap : sums_l (a j ∘ f) (T n) ≤ d := r (Set.mem_range_self _)
  have above : (s : ℝ) ≤ n := Nat.cast_le.mpr l
  linarith

theorem Obstruction_l.not_transport_l (h : Obstruction_l b ι) : ¬ Transport_l b ι := by
  obtain ⟨σ,a,p,zero,forces⟩ := h
  intro ok
  obtain ⟨f,πf,r,u⟩ := ok σ p a (fun _ => 0) zero
  obtain ⟨j,no⟩ := forces f πf r
  have z : Tendsto (sums_l (a j ∘ f)) atTop (𝓝 0) := u j
  exact no z.bddAbove_range

theorem small_family_l {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (bounded : AllBounded_l ι) (a : ι → ℕ → E)
    (null : ∀ j, Tendsto (a j) atTop (𝓝 0)) :
    ∃ cut : Plan, ∀ j, ∀ᶠ t in atTop, ∀ i, cut t ≤ i → ‖a j i‖ ≤ (1/2 : ℝ)^t := by
  have get (j : ι) (t : ℕ) := (Metric.tendsto_atTop.mp (null j)) ((1/2 : ℝ)^t) (by positivity)
  choose F h using get
  obtain ⟨g,w⟩ := bounded F
  refine ⟨g,fun j => ?_⟩
  filter_upwards [w j] with t v
  intro i l
  simpa only [dist_zero_right] using (h j t i (v.trans l)).le

theorem transport_small_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (bounded : AllBounded_l ι) : Transport_l b ι := by
  intro σ p a L s
  have null j := permuted_terms_l (a := a j) (L := L j) p (s j)
  obtain ⟨cut,small⟩ := small_family_l bounded a null
  obtain ⟨r,u⟩ := pace_l pos esc
  obtain ⟨f,πf,w,g⟩ := family_simulation_l u p a small
  refine ⟨f,πf,w,fun j => ?_⟩
  have t : Tendsto (sums_l (a j ∘ σ)) atTop (𝓝 (L j)) := s j
  have y := (g j).add (t.comp (pace_tendsto_l u))
  change Tendsto (sums_l (a j ∘ f)) atTop (𝓝 (L j))
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using y

theorem transport_all_l (pos : ∀ n, 1 ≤ b (n+1)) (loss : BoundedLoss_l b) :
    Transport_l b ι := by
  intro σ p a L s
  obtain ⟨f,q,w,n,z⟩ := BoundedLoss_l.align_l.{0} loss pos p
  refine ⟨f,q,w,fun j => ?_⟩
  have t : Tendsto (sums_l (a j ∘ σ)) atTop (𝓝 (L j)) := s j
  exact t.congr' (eventually_atTop.mpr ⟨n,fun m l => by
    change sums_l (a j ∘ σ) m = sums_l (a j ∘ f) m
    rw [sums_total_l,sums_total_l,z m l (a j)]⟩)

theorem bounding_iff_l (pos : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (loss : ¬ BoundedLoss_l b) : Transport_l b ι ↔ AllBounded_l ι :=
  ⟨fun h => Classical.byContradiction fun no => (obstruction_l loss no).not_transport_l h,
    transport_small_l pos esc⟩

theorem conditional_exists_l : ∃ y : ℕ → ℝ, Ordered_l y 0 ∧ ¬ Summable y := by
  obtain ⟨a,bad,h⟩ := velleman_real_l
  have m : (0 : ℝ) ∈ Range_l a := by rw [h]; exact Set.mem_singleton _
  obtain ⟨σ,p,v⟩ := m
  refine ⟨a ∘ σ,v,fun u => ?_⟩
  have s : Summable a := (Equiv.ofBijective σ p.1).summable_iff.mp u
  exact bad ⟨_,s.hasSum.tendsto_sum_nat⟩

theorem transport_escapes_l [Nonempty ι] (h : Transport_l b ι) :
    (∀ n, 1 ≤ b (n+1)) ∧ Escapes_l b := by
  obtain ⟨a,zero,cond⟩ := conditional_exists_l
  obtain ⟨j⟩ := ‹Nonempty ι›
  apply (conditional_iff_l (b := b) zero cond).mp
  apply Set.eq_univ_of_forall
  intro L
  obtain ⟨σ,p,v⟩ := riemann_l zero cond L
  obtain ⟨f,q,r,z⟩ := h σ p (fun _ => a) (fun _ => L) (fun _ => v)
  exact ⟨f,q,r,z j⟩

/-- 非空指标类型上逐步段数上限的精确分界。
有界亏损时不限制观测族的大小。其余趋于无穷的正上限恰好由
所有该指标族的函数是否有共同最终上界决定。 -/
theorem transport_iff_l [Nonempty ι] :
    Transport_l b ι ↔ (∀ n, 1 ≤ b (n+1)) ∧ Escapes_l b ∧
      (BoundedLoss_l b ∨ AllBounded_l ι) := by
  constructor
  · intro h
    obtain ⟨p,e⟩ := transport_escapes_l h
    by_cases loss : BoundedLoss_l b
    · exact ⟨p,e,Or.inl loss⟩
    exact ⟨p,e,Or.inr ((bounding_iff_l p e loss).mp h)⟩
  rintro ⟨p,e,h|h⟩
  · exact transport_all_l p h
  exact transport_small_l p e h

end YesMetaZFC.VellemanReal
