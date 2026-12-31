import LinePanel

/-! # 同一输入的正副本、负副本与移动编号 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

def sign_l (j : ℕ) : ℝ := if j%16 = 0 then 1 else -1

def parity_l (n : ℕ) : ℝ := if n%2 = 0 then 1 else -1

theorem sign_abs_l (j : ℕ) : |sign_l j| = 1 := by simp [sign_l,apply_ite abs]

theorem flip_l (n : ℕ) : parity_l (n+1) = -parity_l n := by
  unfold parity_l
  split <;> split <;> first | omega | norm_num

structure LineSource_l (A : Set ℝ) (s : ℕ → ℝ) (c : Codes) : Prop where
  band : ∀ n, s n ∈ Set.Icc (0:ℝ) 1
  shift : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ p : Plan, Strict_l p ∧ (∀ n, p n % 4 = 0) ∧
    Tendsto (s ∘ p) atTop (𝓝 t) ∧ ∀ n d, c (p n) d = p n
  lift : ∀ t ∈ A, ∃ (p w : Plan), Strict_l p ∧ (∀ n, p n % 4 = 0) ∧
    (∀ n, sign_l (p n) = parity_l n) ∧
    Tendsto (s ∘ p) atTop (𝓝 t) ∧ Tendsto (c ∘ p) atTop (𝓝 w)
  recover : ∀ (p r w : Plan), Tendsto p atTop atTop → Tendsto r atTop atTop →
    Tendsto (c ∘ p) atTop (𝓝 w) → Tendsto (c ∘ r) atTop (𝓝 w) →
    ∃ t ∈ A, Tendsto (s ∘ p) atTop (𝓝 t) ∧ Tendsto (s ∘ r) atTop (𝓝 t)

theorem alternating_l (w : Plan) : ∃ p : Plan, Strict_l p ∧ (∀ n, p n%4 = 0) ∧
    (∀ n, p n%16 < 8) ∧ (∀ n, sign_l (p n) = parity_l n) ∧
    Tendsto (fun n => dense_l (p n/2)) atTop (𝓝 w) := by
  obtain ⟨a,inc,res,h⟩ := walk_l w 0 (by decide)
  let p n := 2*a n + 4*(n%2)
  refine ⟨p,fun i j l => ?_,fun i => ?_,fun i => ?_,fun i => ?_,?_⟩
  · have := inc i j l
    unfold p
    have := res i
    have := res j
    omega
  · have := res i
    unfold p
    omega
  · have := res i
    unfold p
    omega
  · have := res i
    unfold sign_l parity_l p
    split <;> split <;> first | rfl | omega
  exact h.congr' (Eventually.of_forall fun n => by
    have := res n
    simp only [Function.comp_apply,dense_l,show p n / 2 / 8 = a n / 8 by unfold p; omega])

theorem escaping_l (w : Plan) : ∃ p : Plan, Strict_l p ∧ (∀ n, p n%4 = 0) ∧
    (∀ n, 8 ≤ p n%16) ∧ Tendsto (fun n => dense_l (p n/2)) atTop (𝓝 w) := by
  obtain ⟨a,inc,res,h⟩ := walk_l w 4 (by decide)
  refine ⟨fun n => 2*a n,fun i j l => by dsimp; have := inc i j l; omega,
    fun i => by dsimp; have := res i; omega,fun i => by dsimp; have := res i; omega,?_⟩
  simpa [Function.comp_def] using h

theorem line_sample_l {A : Set ℝ} (sa : AnalyticSet A) (unit : A ⊆ Set.Icc (0:ℝ) 1) :
    ∃ s c, LineSource_l A s c ∧ RationalValues_l s := by
  have b : AnalyticSet (Set.Icc (0:ℝ) 1) := isClosed_Icc.analyticSet
  rw [AnalyticSet] at b sa
  obtain ⟨g,v,range⟩ := b.resolve_left (Set.nonempty_Icc.mpr zero_le_one).ne_empty
  have chooseF : ∃ F : Plan → ℝ, Continuous F ∧ Set.range F ⊆ Set.Icc (0:ℝ) 1 ∧
      (A.Nonempty → Set.range F = A) := by
    rcases sa with e|⟨F,u,w⟩
    · exact ⟨g,v,range.le,fun y => (y.ne_empty e).elim⟩
    exact ⟨F,u,w.le.trans unit,fun _ => w⟩
  obtain ⟨F,fc,fb,fa⟩ := chooseF
  classical
  let real n := A.Nonempty ∧ n%16 < 8
  let val n := dense_l (n/2)
  let s n := if real n then F (val n) else g (val n)
  let c (n : ℕ) := if real n then val n else fun _ : ℕ => n
  have valid n : s n ∈ Set.Icc (0:ℝ) 1 := by
    unfold s
    split
    · exact fb (Set.mem_range_self _)
    exact range.le (Set.mem_range_self _)
  obtain ⟨z,band,rat,same⟩ := round_series_l valid
  have read (p w : Plan) (h : Tendsto p atTop atTop) (u : Tendsto (c ∘ p) atTop (𝓝 w)) :
      F w ∈ A ∧ Tendsto (z ∘ p) atTop (𝓝 (F w)) := by
    have fixed := tendsto_pi_nhds.mp u 0
    rw [nhds_discrete,tendsto_pure] at fixed
    have trueEventually : ∀ᶠ n in atTop, real (p n) := by
      filter_upwards [fixed,h.eventually (eventually_gt_atTop (w 0))] with n e high
      by_contra no
      have : p n = w 0 := by simpa only [Function.comp_apply,c,ite_eq_right no] using e
      exact high.ne this.symm
    obtain ⟨n,r,_⟩ := trueEventually.exists
    refine ⟨(fa r).le (Set.mem_range_self _),(same p h _).mp ?_⟩
    apply ((fc.tendsto w).comp u).congr'
    filter_upwards [trueEventually] with n r
    simp only [Function.comp_apply,s,c,ite_eq_left r]
  refine ⟨z,c,⟨band,?_,?_,?_⟩,rat⟩
  · intro t h
    obtain ⟨w,rfl⟩ := range.ge h
    obtain ⟨p,inc,res,ghost,lim⟩ := escaping_l w
    have mono : StrictMono p := fun _ _ l => inc _ _ l
    have no (n : ℕ) : ¬real (p n) := fun e => (ghost n).not_gt e.2
    refine ⟨p,inc,res,(same _ mono.tendsto_atTop _).mp ?_,fun n d => by
      simp only [c,ite_eq_right (no n)]⟩
    exact ((v.tendsto w).comp lim).congr'
      (Eventually.of_forall fun n => by simp only [Function.comp_apply,s,ite_eq_right (no n),val])
  · intro t h
    have ne : A.Nonempty := ⟨t,h⟩
    obtain ⟨w,rfl⟩ := (fa ne).ge h
    obtain ⟨p,inc,res,gen,alt,lim⟩ := alternating_l w
    have mono : StrictMono p := fun _ _ l => inc _ _ l
    have yes (n : ℕ) : real (p n) := ⟨ne,gen n⟩
    refine ⟨p,w,inc,res,alt,(same _ mono.tendsto_atTop _).mp ?_,?_⟩
    · exact ((fc.tendsto w).comp lim).congr' (Eventually.of_forall fun n => by
        simp only [Function.comp_apply,s,ite_eq_left (yes n),val])
    exact lim.congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_apply,c,ite_eq_left (yes n),val])
  intro p r w hp hr up ur
  exact ⟨_,(read p w hp up).1,(read p w hp up).2,(read r w hr ur).2⟩

end
end YesMetaZFC.PeakLimits
