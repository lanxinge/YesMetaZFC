import PeakSeries

/-! # 三段排列的每个中间读数都受控制 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

variable {V : Table I} {f p : Plan} {i j k u v t m : ℕ} {L : I → ℝ}

theorem before_peak_l (V : Table I) (h : u ≤ k+1) (a : I) :
    level_l V (peak_l k-u) a = (1 - (u : ℝ)/(k+1))*V k a := by
  have eq : peak_l k - u = left_l k + (k+1-u) := by unfold peak_l; omega
  rw [eq,up_l V (by omega : k+1-u ≤ k+1),Nat.cast_sub h,Nat.cast_succ]
  field_simp

theorem drain_read_l (q : Function.Bijective f)
    (state : Urn.Gone_l f t = Inside_l i m j u v) (l : i < m) (r : m < j)
    (a : v ≤ u) (b : u ≤ m+1) (V : Table I) (z : I) :
    read_l V f t z = V i z + V j z + (((u : ℝ)-v)/(m+1))*V m z := by
  have start := before_l l
  have finish : left_l (m+1) ≤ peak_l j := (starts_l.le_l r).trans (first_l _).le
  have first : peak_l m = left_l m+(m+1) := rfl
  have last := split_l m
  rw [Inside_l] at state
  rw [sum_three_l V q state (by omega) (by omega) (by omega) finish,
    high_l,before_peak_l V b,down_l V (a.trans b),zero_l,high_l]
  ring

theorem shift_read_l (q : Function.Bijective f)
    (state : Urn.Gone_l f t = Trade_l i j k u v) (l : i < j) (r : j < k)
    (a : u ≤ i+1) (b : v ≤ k+1) (V : Table I) (z : I) :
    read_l V f t z =
      (1 - (u : ℝ)/(i+1))*V i z + V j z + ((v : ℝ)/(k+1))*V k z := by
  have ab := split_l i
  have bc : left_l (i+1) ≤ peak_l j := (starts_l.le_l l).trans (first_l _).le
  rw [Trade_l] at state
  rw [sum_three_l V q state (by omega) bc (before_l r).le (by omega),
    down_l V a,zero_l,high_l,zero_l,up_l V b]
  ring

theorem aligned_bound_l (close : Aligned_l i k u v) :
    |(v : ℝ)/(k+1) - (u : ℝ)/(i+1)| ≤ 1/((i : ℝ)+1) := by
  have e : (u : ℝ)*(k+1) ≤ v*(i+1 : ℝ)+(k+1) := by exact_mod_cast close.1
  have d : (v : ℝ)*(i+1) ≤ u*(k+1 : ℝ)+(k+1) := by exact_mod_cast close.2
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private theorem numerical_l {x y z a b L δ : ℝ} (l : 0 ≤ a) (u : a ≤ 1)
    (m : 0 ≤ b) (n : b ≤ 1) (flat : |b-a| < δ) (bound : |L| ≤ 1)
    (r : |x-L| < δ) (s : |y-L| < δ) (t : |z-L| < δ) :
    |(1-a)*x+y+b*z - 2*L| < 4*δ := by
  have g : (1-a)*x+y+b*z - 2*L =
      ((1-a)*(x-L)+(y-L)) + b*(z-L)+(b-a)*L := by ring
  rw [g]
  have one : |(1-a)*(x-L)| < δ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr u)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt r
  have two : |b*(z-L)| < δ := by
    rw [abs_mul,abs_of_nonneg m]
    exact (mul_le_of_le_one_left (abs_nonneg _) n).trans_lt t
  have three : |(b-a)*L| < δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) bound).trans_lt flat
  rw [abs_lt] at one two three s ⊢
  constructor <;> linarith

theorem read_close_l (q : Function.Bijective f) (l : i < j) (r : j < k)
    (w : Phase_l i j k (Urn.Gone_l f t)) (z : I) {y δ : ℝ}
    (tiny : 1/((i : ℝ)+1) < δ) (norm : ∀ n, |V n z| ≤ 1) (bound : |y| ≤ 1)
    (lo : |V i z-y| < δ) (mid : |V j z-y| < δ) (hi : |V k z-y| < δ) :
    |read_l V f t z - 2*y| < 4*δ := by
  rcases w with ⟨m,u,v,a,b,c,d,e,state⟩ | ⟨u,v,a,b,h,state⟩
  · rw [drain_read_l q state a b c e]
    have sm : |(((u : ℝ)-v)/(m+1))*V m z| < δ := by
      have h1 : (v : ℝ) ≤ u := by exact_mod_cast c
      have h2 : (u : ℝ) ≤ v+1 := by exact_mod_cast d
      have h3 : (i : ℝ)+1 ≤ m+1 := by exact_mod_cast Nat.succ_le_succ a.le
      rw [abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) (by positivity))]
      exact (mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr h1) (by positivity))
        (norm m)).trans_lt ((div_le_div₀ zero_le_one (by linarith) (by positivity)
        h3).trans_lt tiny)
    rw [abs_lt] at sm lo mid ⊢
    constructor <;> linarith
  rw [shift_read_l q state l r a b]
  apply numerical_l _ _ _ _ ((aligned_bound_l h).trans_lt tiny) bound lo mid hi
  · positivity
  · rw [div_le_one (by positivity)]
    exact_mod_cast a
  · positivity
  · rw [div_le_one (by positivity)]
    exact_mod_cast b

def Moving_l (f p : Plan) : Prop :=
  ∀ N, ∃ b, ∀ t, b ≤ t → ∃ n, N ≤ n ∧
    Phase_l (p n) (p (n+1)) (p (n+2)) (Urn.Gone_l f t)

theorem late_l (πf : Function.Bijective f) (a : Strict_l p) (w : Moving_l f p)
    {ε : ℝ} (pos : 0 < ε) (n : ℕ) :
    ∃ b, ∀ t, b ≤ t → ∀ z : I, ∀ y : ℝ, (∀ m, |V m z| ≤ 1) → |y| ≤ 1 →
      (∀ j, n ≤ j → |V (p j) z - y| < ε/4) →
      |read_l V f t z - 2*y| < ε := by
  obtain ⟨m,e⟩ := Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (ε/4) (by positivity)
  obtain ⟨b,h⟩ := w (n+m)
  refine ⟨b,fun t l z y norm bound near => ?_⟩
  obtain ⟨j,u,d⟩ := h t l
  have small := e (p j) (by have := a.high_l j; omega)
  rw [Real.dist_eq,sub_zero] at small
  have c := read_close_l πf (a j (j+1) (by omega)) (a (j+1) (j+2) (by omega)) d z
    ((le_abs_self _).trans_lt small) norm bound
    (near j (by omega)) (near (j+1) (by omega)) (near (j+2) (by omega))
  exact c.trans_le (by linarith)

theorem double_uniform_l (a : Strict_l p) (norm : ∀ n i, |V n i| ≤ 1)
    (bound : ∀ i, |L i| ≤ 1) (limit : Uniform_l (V ∘ p) L) :
    ∃ f, Good_l 3 f ∧ Uniform_l (read_l V f) (fun i => 2*L i) := by
  obtain ⟨f,πf,room,w⟩ := peaks_l a
  refine ⟨f,⟨πf,room⟩,fun ε pos => ?_⟩
  obtain ⟨n,d⟩ := limit (ε/4) (by positivity)
  obtain ⟨b,r⟩ := late_l (V := V) πf a w pos n
  exact ⟨b,fun t h i => r t h i _ (fun m => norm m i) (bound i) (fun j l => d j l i)⟩

theorem double_weak_l (a : Strict_l p) (norm : ∀ n i, |V n i| ≤ 1)
    (bound : ∀ i, |L i| ≤ 1) (limit : Weak_l (V ∘ p) L) :
    ∃ f, Good_l 3 f ∧ Weak_l (read_l V f) (fun i => 2*L i) := by
  obtain ⟨f,πf,room,w⟩ := peaks_l a
  refine ⟨f,⟨πf,room⟩,fun i => Metric.tendsto_atTop.mpr (fun ε pos => ?_)⟩
  obtain ⟨n,d⟩ := Metric.tendsto_atTop.mp (limit i) (ε/4) (by positivity)
  obtain ⟨b,r⟩ := late_l (V := V) πf a w pos n
  refine ⟨b,fun t h => ?_⟩
  rw [Real.dist_eq]
  exact r t h i _ (fun m => norm m i) (bound i) (fun j l => by
    simpa only [Function.comp_apply,Real.dist_eq] using d j l)

end
end YesMetaZFC.PeakLimits
