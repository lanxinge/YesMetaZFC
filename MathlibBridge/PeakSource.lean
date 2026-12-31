import PeakMotion
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # 用同一列候选值同时表示解析集和它的任意闭上界 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

abbrev Codes := ℕ → Plan

def Digits_l (c : Codes) (p : Plan) : Prop :=
  ∀ d, ∃ k : ℕ, ∀ᶠ n in atTop, c (p n) d ≤ k

structure Source_l (A B : Set ℝ) (s : ℕ → ℝ) (c : Codes) : Prop where
  band : ∀ n, s n ∈ Set.Icc (0:ℝ) 1
  shadow : ∀ t ∈ B, ∃ p : Plan, Strict_l p ∧ (∀ n, p n % 4 = 0) ∧
    Tendsto (s ∘ p) atTop (𝓝 t) ∧ ∀ n d, c (p n) d = p n
  truth : ∀ t ∈ A, ∃ (p : Plan) (w : Plan), Strict_l p ∧ (∀ n, p n % 4 = 0) ∧
    Tendsto (s ∘ p) atTop (𝓝 t) ∧ Tendsto (c ∘ p) atTop (𝓝 w)
  closed : ∀ p : Plan, Tendsto p atTop atTop → ∀ t,
    Tendsto (s ∘ p) atTop (𝓝 t) → t ∈ B
  exact : ∀ p : Plan, Tendsto p atTop atTop → ∀ t,
    Tendsto (s ∘ p) atTop (𝓝 t) → Digits_l c p → t ∈ A

theorem compact_digits_l {c : Codes} {p : Plan} (h : Digits_l c p) :
    ∃ w : Plan, ∃ k : Plan, StrictMono k ∧ Tendsto ((c ∘ p) ∘ k) atTop (𝓝 w) := by
  have each d : ∃ m, ∀ i, c (p i) d ≤ m := by
    obtain ⟨s,v⟩ := h d
    obtain ⟨n,r⟩ := eventually_atTop.mp v
    obtain ⟨y,b⟩ := finite_bound_l (fun i => c (p i) d) n
    refine ⟨s+y,fun i => ?_⟩
    rcases lt_or_ge i n with l|l
    · exact (b _ l).le.trans (Nat.le_add_left _ _)
    exact (r i l).trans (Nat.le_add_right _ _)
  choose m v using each
  have comp : IsCompact {z : Plan | ∀ d, z d ∈ Set.Iic (m d)} :=
    isCompact_pi_infinite (fun d => (Set.finite_Iic (m d)).isCompact)
  obtain ⟨w,_,k,r,g⟩ := comp.tendsto_subseq (x := c ∘ p) (fun i d => v d i)
  exact ⟨w,k,r,g⟩

def dense_l (i : ℕ) := TopologicalSpace.denseSeq Plan (Nat.unpair (i/8)).1

theorem walk_l (w : Plan) (r : ℕ) (l : r < 8) :
    ∃ p : Plan, Strict_l p ∧ (∀ n, p n % 8 = r) ∧ Tendsto (dense_l ∘ p) atTop (𝓝 w) := by
  obtain ⟨y,range,lim⟩ := mem_closure_iff_seq_limit.mp (TopologicalSpace.denseRange_denseSeq Plan w)
  choose g u using range
  let h i j := 8 * Nat.pair (g i) (j+1) + r
  let p : Plan := Nat.rec (h 0 0) (fun n m => h (n+1) m)
  have at_h i : ∃ j, p i = h i j := by
    cases i with
    | zero => exact ⟨0,rfl⟩
    | succ n => exact ⟨p n,rfl⟩
  have inc : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    change p n < 8*Nat.pair (g (n+1)) (p n+1)+r
    have := Nat.right_le_pair (g (n+1)) (p n+1)
    omega
  refine ⟨p,fun _ _ v => inc v,fun n => ?_,lim.congr' (Eventually.of_forall fun n => ?_)⟩
  · obtain ⟨j,e⟩ := at_h n
    rw [e]
    unfold h
    omega
  obtain ⟨j,e⟩ := at_h n
  rw [Function.comp_apply,dense_l,e,
    show h n j / 8 = Nat.pair (g n) (j+1) by unfold h; omega,Nat.unpair_pair]
  exact (u n).symm

theorem sample_l {A B : Set ℝ} (sa : AnalyticSet A) (sb : IsClosed B)
    (sub : A ⊆ B) (unit : B ⊆ Set.Icc (0:ℝ) 1) (ne : B.Nonempty) :
    ∃ s c, Source_l A B s c := by
  have b := sb.analyticSet
  rw [AnalyticSet] at b sa
  obtain ⟨g,v,range⟩ := b.resolve_left ne.ne_empty
  have chooseF : ∃ F : Plan → ℝ, Continuous F ∧ Set.range F ⊆ B ∧
      (A.Nonempty → Set.range F = A) := by
    rcases sa with e|⟨F,u,w⟩
    · exact ⟨g,v,range.le,fun y => (y.ne_empty e).elim⟩
    exact ⟨F,u,w.le.trans sub,fun _ => w⟩
  obtain ⟨F,fc,fb,fa⟩ := chooseF
  classical
  let real n := A.Nonempty ∧ n % 8 = 0
  let s n := if real n then F (dense_l n) else g (dense_l n)
  let c (n : ℕ) := if real n then dense_l n else fun _ : ℕ => n
  have valid n : s n ∈ B := by
    unfold s
    split
    · exact fb (Set.mem_range_self _)
    exact range.le (Set.mem_range_self _)
  refine ⟨s,c,fun n => unit (valid n),?_,?_,fun p _ _ z =>
    sb.mem_of_tendsto z (Eventually.of_forall fun n => valid (p n)),?_⟩
  · intro t h
    obtain ⟨w,rfl⟩ := range.ge h
    obtain ⟨p,inc,m,lim⟩ := walk_l w 4 (by decide)
    have no n : ¬ real (p n) := by unfold real; rw [m]; simp
    refine ⟨p,inc,fun n => by have := m n; omega,?_,fun n d => ?_⟩
    · exact ((v.tendsto w).comp lim).congr' (Eventually.of_forall fun n => by
        simp [s,no])
    simp [c,no]
  · intro t h
    have yes : A.Nonempty := ⟨t,h⟩
    obtain ⟨w,rfl⟩ := (fa yes).ge h
    obtain ⟨p,inc,m,lim⟩ := walk_l w 0 (by decide)
    have ok n : real (p n) := ⟨yes,m n⟩
    refine ⟨p,w,inc,fun n => by have := m n; omega,?_,?_⟩
    · exact ((fc.tendsto w).comp lim).congr' (Eventually.of_forall fun n => by simp [s,ok])
    exact lim.congr' (Eventually.of_forall fun n => by simp [c,ok])
  intro p up t z digits
  obtain ⟨m,l⟩ := digits 0
  have good : ∀ᶠ n in atTop, real (p n) := by
    filter_upwards [l,tendsto_atTop.mp up (m+1)] with n a b
    by_contra no
    simp only [c,no,ite_false] at a
    omega
  obtain ⟨w,k,ik,lim⟩ := compact_digits_l digits
  have eq : (s ∘ p) =ᶠ[atTop] (F ∘ (c ∘ p)) := by
    filter_upwards [good] with n a
    simp only [Function.comp_apply,s,c,a,ite_true]
  have endpt := (z.congr' eq).comp ik.tendsto_atTop
  have u := tendsto_nhds_unique endpt ((fc.tendsto w).comp lim)
  obtain ⟨_,non⟩ := good.exists
  rw [u,← fa non.1]
  exact Set.mem_range_self _

def RationalValues_l (s : ℕ → ℝ) := ∀ n, ∃ q : ℚ, (q : ℝ) = s n

theorem round_series_l {s : ℕ → ℝ} (band : ∀ n, s n ∈ Set.Icc (0:ℝ) 1) :
    ∃ z, (∀ n, z n ∈ Set.Icc (0:ℝ) 1) ∧ RationalValues_l z ∧
      ∀ p : Plan, Tendsto p atTop atTop → ∀ t,
        Tendsto (s ∘ p) atTop (𝓝 t) ↔ Tendsto (z ∘ p) atTop (𝓝 t) := by
  have approx n : ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      |(q : ℝ)-s n| < 1/((n:ℝ)+1) := by
    have y := band n
    have d : 0 < 1/((n:ℝ)+1) := by positivity
    rcases y.1.eq_or_lt with z|l
    · refine ⟨0,by norm_num,?_⟩
      simpa [← z] using d
    obtain ⟨q,b,e⟩ := exists_rat_btwn
      (show max 0 (s n-1/((n:ℝ)+1)) < s n from max_lt l (by linarith))
    obtain ⟨v,w⟩ := max_lt_iff.mp b
    refine ⟨q,⟨v.le,e.le.trans y.2⟩,?_⟩
    rw [abs_lt]
    constructor <;> linarith
  choose q ok using approx
  let z n := (q n : ℝ)
  have van : Tendsto (fun n => z n-s n) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε pe
    obtain ⟨m,u⟩ := Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε pe
    refine ⟨m,fun n l => ?_⟩
    have w := u n l
    rw [Real.dist_eq,sub_zero] at w ⊢
    exact (ok n).2.trans ((le_abs_self _).trans_lt w)
  have same (p : Plan) (hi : Tendsto p atTop atTop) t :
      Tendsto (s ∘ p) atTop (𝓝 t) ↔ Tendsto (z ∘ p) atTop (𝓝 t) := by
    have w : Tendsto (fun n => z (p n)-s (p n)) atTop (𝓝 0) := van.comp hi
    constructor
    · intro v
      simpa only [Function.comp_def,sub_add_cancel,zero_add] using w.add v
    intro v
    simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using v.sub w
  exact ⟨z,fun n => (ok n).1,fun n => ⟨q n,rfl⟩,same⟩

theorem Source_l.rational_l {s : ℕ → ℝ} {c : Codes} {A B : Set ℝ}
    (src : Source_l A B s c) : ∃ z, Source_l A B z c ∧ RationalValues_l z := by
  obtain ⟨z,band,rat,same⟩ := round_series_l src.band
  refine ⟨z,⟨band,?_,?_,fun p h t e => src.closed p h t ((same p h _).mpr e),
    fun p h t e => src.exact p h t ((same p h _).mpr e)⟩,rat⟩
  · intro t h
    obtain ⟨p,d,a,v,w⟩ := src.shadow t h
    have inc : StrictMono p := fun _ _ s => d _ _ s
    exact ⟨p,d,a,(same p inc.tendsto_atTop _).mp v,w⟩
  intro t h
  obtain ⟨p,w,d,a,v,e⟩ := src.truth t h
  have inc : StrictMono p := fun _ _ s => d _ _ s
  exact ⟨p,w,d,a,(same p inc.tendsto_atTop _).mp v,e⟩

end
end YesMetaZFC.PeakLimits
