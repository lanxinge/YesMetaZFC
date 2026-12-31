import Velleman
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Tracking
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # 给定趋向无穷的区间数上限后跟踪任意重排的部分和

时表只依赖每一步允许使用的区间数。可以同时跟踪可数多条零列，
也可以先给出共同控制例外项的函数。一般部分和不要求收敛。
-/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

universe u
variable {E : Type u} [NormedAddCommGroup E]
variable {r b f σ cut : Plan} {D : Masks.Bits}

def sums_l (a : ℕ → E) (t : ℕ) := ∑ i ∈ Finset.range t, a i

theorem sums_total_l (a : ℕ → E) (t : ℕ) : sums_l a t = Arrival.total_l a t := by
  induction t with
  | zero => simp [sums_l,Arrival.total_l]
  | succ t ih => rw [sums_l,Finset.sum_range_succ,← sums_l,ih,Arrival.total_l]

theorem pace_tendsto_l (p : Pace_l b r) : Tendsto r atTop atTop :=
  tendsto_atTop.mpr fun k => eventually_atTop.mpr (p.escape k)

theorem tracks_sub_l (u : Pace_l b r) (w : Tracks_l r σ cut f D)
    (a z : ℕ → E) (h : ∀ i, D i → z i = a i) (t : ℕ) :
    sums_l (a ∘ f) t - sums_l (a ∘ σ) (r t) =
      sums_l (z ∘ f) t - sums_l (z ∘ σ) (r t) := by
  have e := w.exact_l u (fun i => a i - z i)
    (fun i iD => by rw [h i iD,sub_self]) t
  rw [← sums_total_l,← sums_total_l] at e
  simp only [sums_l,Function.comp_apply,Finset.sum_sub_distrib] at e ⊢
  grind

theorem tracks_limit_l (u : Pace_l b r) (w : Tracks_l r σ cut f D)
    (πf : Function.Bijective f) (πσ : Function.Bijective σ)
    (a z : ℕ → E) (eq : ∀ i, D i → z i = a i) (hs : Summable (z ∘ f)) :
    Tendsto (fun t => sums_l (a ∘ f) t - sums_l (a ∘ σ) (r t)) atTop (𝓝 0) := by
  have hz : HasSum z (∑' i, (z ∘ f) i) := (Equiv.ofBijective f πf).hasSum_iff.mp hs.hasSum
  have s : HasSum (z ∘ σ) (∑' i, (z ∘ f) i) := (Equiv.ofBijective σ πσ).hasSum_iff.mpr hz
  have v := hs.hasSum.tendsto_sum_nat.sub (s.tendsto_sum_nat.comp (pace_tendsto_l u))
  rw [sub_self] at v
  exact v.congr' (Eventually.of_forall fun t => (tracks_sub_l u w a z eq t).symm)

theorem sim_limit_l [CompleteSpace E] (u : Pace_l b r) (w : Tracks_l r σ cut f D)
    (πf : Function.Bijective f) (πσ : Function.Bijective σ)
    (a : ℕ → E) (small : ∀ᶠ t in atTop, ∀ i, cut t ≤ i → ‖a i‖ ≤ (1/2 : ℝ)^t) :
    Tendsto (fun t => sums_l (a ∘ f) t - sums_l (a ∘ σ) (r t)) atTop (𝓝 0) := by
  classical
  let z i := if D i then a i else 0
  refine tracks_limit_l u w πf πσ a z (fun _ d => ite_eq_left d) ?_
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [small] with t bound
  simp only [Function.comp_apply,z]
  split
  · next yes => exact bound _ (w.far _ yes)
  rw [norm_zero]
  positivity

/-- 预先给定一个共同模数，只需每个坐标各自在充分晚时满足它。 -/
theorem family_simulation_l [CompleteSpace E] {ι : Type*} (u : Pace_l b r)
    (πσ : Function.Bijective σ) (a : ι → ℕ → E)
    (small : ∀ j, ∀ᶠ t in atTop, ∀ i, cut t ≤ i → ‖a j i‖ ≤ (1/2 : ℝ)^t) :
    ∃ f : ℕ → ℕ, Function.Bijective f ∧ Within_l b f ∧ ∀ j,
      Tendsto (fun t => sums_l (a j ∘ f) t - sums_l (a j ∘ σ) (r t)) atTop (𝓝 0) := by
  obtain ⟨f,D,πf,room,w⟩ := thinning_l u πσ cut
  exact ⟨f,πf,room,fun j => sim_limit_l u w πf πσ (a j) (small j)⟩

theorem common_modulus_l (a : ℕ → ℕ → E) (null : ∀ j, Tendsto (a j) atTop (𝓝 0)) :
    ∃ cut : Plan, ∀ j, ∀ᶠ t in atTop, ∀ i, cut t ≤ i → ‖a j i‖ ≤ (1/2 : ℝ)^t := by
  have stage (t : ℕ) : ∃ n : ℕ, ∀ j, j ≤ t → ∀ i, n ≤ i → ‖a j i‖ ≤ (1/2 : ℝ)^t := by
    have get (j : ℕ) := (Metric.tendsto_atTop.mp (null j)) ((1/2 : ℝ)^t) (by positivity)
    choose g h using get
    obtain ⟨n,w⟩ := finite_bound_l g (t+1)
    refine ⟨n,fun j l i v => ?_⟩
    have e := h j i ((w j (Nat.lt_succ_of_le l)).le.trans v)
    simpa only [dist_zero_right] using e.le
  choose cut h using stage
  exact ⟨cut,fun j => eventually_atTop.mpr ⟨j,fun t l => h t j l⟩⟩

/-- 时间表 r 先于目标置换和可数条观测列选定。单个新置换精确满足
每一步的区间数要求，同时按 r 跟踪可数多条部分和轨迹，误差趋零。 -/
theorem countable_simulation_l [CompleteSpace E] (room : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b) :
    ∃ r, Pace_l b r ∧ ∀ (σ : ℕ → ℕ), Function.Bijective σ →
      ∀ a : ℕ → ℕ → E, (∀ j, Tendsto (a j) atTop (𝓝 0)) →
        ∃ f : ℕ → ℕ, Function.Bijective f ∧ Within_l b f ∧ ∀ j,
          Tendsto (fun t => sums_l (a j ∘ f) t - sums_l (a j ∘ σ) (r t)) atTop (𝓝 0) := by
  obtain ⟨r,u⟩ := pace_l room esc
  refine ⟨r,u,fun σ πσ a null => ?_⟩
  obtain ⟨cut,w⟩ := common_modulus_l a null
  exact family_simulation_l u πσ a w

def AllowedSums_l (b : Plan) (a : ℕ → E) : Set E :=
  {L | ∃ f, Function.Bijective f ∧ Within_l b f ∧ Tendsto (sums_l (a ∘ f)) atTop (𝓝 L)}

def FreeSums_l (a : ℕ → E) : Set E :=
  {L | ∃ f, Function.Bijective f ∧ Tendsto (sums_l (a ∘ f)) atTop (𝓝 L)}

theorem terms_l {a : ℕ → E} {L : E} (s : Tendsto (sums_l a) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 0) := by
  have v := (s.comp (tendsto_add_atTop_nat 1)).sub s
  simpa only [Function.comp_def,sums_l,Finset.sum_range_succ,add_sub_cancel_left,sub_self] using v

theorem permuted_terms_l {a : ℕ → E} {L : E} (πσ : Function.Bijective σ)
    (s : Tendsto (sums_l (a ∘ σ)) atTop (𝓝 L)) : Tendsto a atTop (𝓝 0) := by
  let e := Equiv.ofBijective σ πσ
  have h : Tendsto (a ∘ e) atTop (𝓝 0) := terms_l s
  have d : Tendsto (e.symm : ℕ → ℕ) atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using e.symm.injective.tendsto_cofinite
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using h.comp d

/-- 所有趋向无穷的上限都精确保留无约束重排的和集。
该命题对原级数没有预先的收敛、可重排或零列假设。 -/
theorem full_range_l [CompleteSpace E] (room : ∀ n, 1 ≤ b (n+1)) (esc : Escapes_l b)
    (a : ℕ → E) : AllowedSums_l b a = FreeSums_l a := by
  apply Set.ext
  intro L
  constructor
  · rintro ⟨f,πf,_,s⟩
    exact ⟨f,πf,s⟩
  rintro ⟨σ,πσ,s⟩
  obtain ⟨r,u,h⟩ := countable_simulation_l (E := E) room esc
  obtain ⟨f,πf,p,g⟩ := h σ πσ (fun _ => a) (fun _ => permuted_terms_l πσ s)
  refine ⟨f,πf,p,?_⟩
  have y := (g 0).add (s.comp (pace_tendsto_l u))
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using y

end YesMetaZFC.VellemanReal
