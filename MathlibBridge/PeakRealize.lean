import PeakCode

/-! # 在闭集上逐坐标达到圆弧，在解析集上按统一误差达到圆弧 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

def Plane_l (t : ℝ) (y : Cell → ℝ) := y first = 2*X_l t ∧ y second = 2*Y_l t

def Hit_l (V : Table Cell) (t : ℝ) :=
  ∃ (f : Plan) (L : Cell → ℝ), Good_l 3 f ∧ Uniform_l (read_l V f) L ∧
    Vanishing_l L ∧ Plane_l t L

def ShadowHit_l (V : Table Cell) (t : ℝ) :=
  ∃ (f : Plan) (L : Cell → ℝ), Good_l 3 f ∧ Weak_l (read_l V f) L ∧
    Vanishing_l L ∧ Plane_l t L

variable {s : ℕ → ℝ} {c : Codes} {p f w : Plan} {t : ℝ} {A B : Set ℝ}

theorem frame_motion_l (m : ∀ n, p n % 4 = 0)
    (lim : Tendsto (s ∘ p) atTop (𝓝 t)) :
    Tendsto (fun n => coded_l s c (p n) first) atTop (𝓝 (X_l t)) ∧
      Tendsto (fun n => coded_l s c (p n) second) atTop (𝓝 (Y_l t)) := by
  constructor
  · simpa only [coded_l,m,ite_true,first,row_l,frame_l,Function.comp_def]
      using (continuousX_l.tendsto t).comp lim
  simpa only [coded_l,m,ite_true,second,row_l,frame_l,Function.comp_def]
    using (continuousY_l.tendsto t).comp lim

theorem hidden_limit_l (inc : Strict_l p) (m : ∀ n, p n % 4 = 0)
    (lim : Tendsto (s ∘ p) atTop (𝓝 t)) (word : Tendsto (c ∘ p) atTop (𝓝 w)) :
    Uniform_l (coded_l s c ∘ p) (branch_l t w) := by
  intro ε pe
  obtain ⟨D,b⟩ := Metric.tendsto_atTop.mp decay_l _ pe
  have letters : ∀ᶠ n in atTop, ∀ i ∈ Finset.range D, c (p n) i = w i := by
    rw [eventually_all_finset]
    intro i _
    have h := tendsto_pi_nhds.mp word i
    rwa [nhds_discrete,tendsto_pure] at h
  obtain ⟨N,y⟩ := eventually_atTop.mp letters
  obtain ⟨x1,x2⟩ := frame_motion_l (c := c) m lim
  obtain ⟨k,k1⟩ := Metric.tendsto_atTop.mp x1 ε pe
  obtain ⟨r,r1⟩ := Metric.tendsto_atTop.mp x2 ε pe
  refine ⟨N+D+k+r,fun n l i => ?_⟩
  match i with
  | .inl 0 => exact (Real.dist_eq _ _ ▸ k1 n (by omega) : |coded_l s c (p n) first-X_l t| < ε)
  | .inl 1 => exact (Real.dist_eq _ _ ▸ r1 n (by omega) : |coded_l s c (p n) second-Y_l t| < ε)
  | .inl (i+2) => simp [coded_l,m,row_l,branch_l,frame_l,pe]
  | .inr (i,j) =>
    simp only [Function.comp_apply,coded_l,m,ite_true,row_l,branch_l,frame_l]
    by_cases first : i < D
    · have high := inc.high_l n
      simp [show i < p n by omega,y n (by omega) i (Finset.mem_range.mpr first),pe]
    have small := b i (le_of_not_gt first)
    rw [Real.dist_eq,sub_zero] at small
    split <;> split <;> simp [small,pe]

theorem phantom_l (inc : Strict_l p) (m : ∀ n, p n % 4 = 0)
    (lim : Tendsto (s ∘ p) atTop (𝓝 t)) (word : ∀ n i, c (p n) i = p n) :
    Weak_l (coded_l s c ∘ p) (trace_l t) := by
  obtain ⟨x1,x2⟩ := frame_motion_l (c := c) m lim
  intro i
  match i with
  | .inl 0 => exact x1
  | .inl 1 => exact x2
  | .inl (i+2) => simp [coded_l,m,row_l,trace_l,frame_l]
  | .inr (i,j) =>
    apply tendsto_nhds_of_eventually_eq
    refine eventually_atTop.mpr ⟨j+1,fun n l => ?_⟩
    have := inc.high_l n
    simp [coded_l,m,row_l,word,trace_l,frame_l,show p n ≠ j by omega]

theorem trace_vanish_l (t : ℝ) : Vanishing_l (fun i => 2*trace_l t i) := by
  intro ε p
  refine ⟨{first,second},fun i h => ?_⟩
  match i with
  | .inl 0 => exact (h (Finset.mem_insert_self _ _)).elim
  | .inl 1 => exact (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
  | .inl (_+2) => simp [trace_l,frame_l,p]
  | .inr _ => simp [trace_l,frame_l,p]

theorem branch_vanish_l (t : ℝ) (w : Plan) : Vanishing_l (fun i => 2*branch_l t w i) := by
  intro ε p
  obtain ⟨n,h⟩ := Metric.tendsto_atTop.mp decay_l _ (half_pos p)
  refine ⟨sites_l w n,fun i out => ?_⟩
  match i with
  | .inl 0 => exact (out (Finset.mem_union_left _ (Finset.mem_insert_self _ _))).elim
  | .inl 1 => exact (out (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).elim
  | .inl (_+2) => simp [branch_l,frame_l,p]
  | .inr (d,j) =>
    simp only [branch_l,frame_l]
    split
    · next eq =>
      have high : n ≤ d := le_of_not_gt fun v => out (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d,Finset.mem_range.mpr v,by rw [← eq]; rfl⟩))
      have e := h _ high
      rw [Real.dist_eq,sub_zero] at e
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    simp [p]

theorem Source_l.realize_l (src : Source_l A B s c) (h : t ∈ A) : Hit_l (coded_l s c) t := by
  obtain ⟨p,w,q,m,lim,word⟩ := src.truth t h
  obtain ⟨f,r,e⟩ := double_uniform_l q (code_bound_l s c) (branch_bound_l _ _)
    (hidden_limit_l q m lim word)
  exact ⟨f,_,r,e,branch_vanish_l _ _,rfl,rfl⟩

theorem Source_l.shadow_l (src : Source_l A B s c) (h : t ∈ B) :
    ∃ f, Good_l 3 f ∧ Weak_l (read_l (coded_l s c) f) (fun i => 2*trace_l t i) :=
  let ⟨_,q,m,lim,word⟩ := src.shadow t h
  double_weak_l q (code_bound_l s c) (trace_bound_l _) (phantom_l q m lim word)

end
end YesMetaZFC.PeakLimits
