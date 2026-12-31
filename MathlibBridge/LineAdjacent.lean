import LineTable

/-! # 连续两个峰的和收敛就够了 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

variable {V : Table I} {f p : Plan} {i j k t : ℕ} {L : I → ℝ}

theorem adjacent_close_l (q : Function.Bijective f) (l : i < j) (r : j < k)
    (w : Phase_l i j k (Urn.Gone_l f t)) (z : I) {y δ : ℝ}
    (tiny : 1/((i : ℝ)+1) < δ) (norm : ∀ n, |V n z| ≤ 1)
    (lo : |V i z+V j z-y| < δ) (hi : |V j z+V k z-y| < δ) :
    |read_l V f t z - y| < 3*δ := by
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
    rw [abs_lt] at sm lo ⊢
    constructor <;> linarith
  rw [shift_read_l q state l r a b]
  let x := (u : ℝ)/(i+1)
  let y' := (v : ℝ)/(k+1)
  have xp : 0 ≤ x := by unfold x; positivity
  have xq : x ≤ 1 := by
    unfold x
    rw [div_le_one (by positivity)]
    exact_mod_cast a
  have approx : |y'-x| < δ := (aligned_bound_l h).trans_lt tiny
  have small : |(y'-x)*V k z| < δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm k)).trans_lt approx
  have one : |(1-x)*(V i z+V j z-y)| < δ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr xq)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt lo
  have two : |x*(V j z+V k z-y)| < δ := by
    rw [abs_mul,abs_of_nonneg xp]
    exact (mul_le_of_le_one_left (abs_nonneg _) xq).trans_lt hi
  change |(1-x)*V i z + V j z + y'*V k z-y| < _
  rw [abs_lt] at one two small ⊢
  constructor <;> linarith

theorem adjacent_l (a : Strict_l p) (norm : ∀ n i, |V n i| ≤ 1)
    (limit : Uniform_l (fun n z => V (p n) z + V (p (n+1)) z) L) :
    ∃ f, Good_l 3 f ∧ Uniform_l (read_l V f) L := by
  obtain ⟨f,q,room,w⟩ := peaks_l a
  refine ⟨f,⟨q,room⟩,fun ε pos => ?_⟩
  obtain ⟨n,near⟩ := limit (ε/3) (by positivity)
  obtain ⟨m,e⟩ := Metric.tendsto_atTop.mp decay_l (ε/3) (by positivity)
  obtain ⟨b,h⟩ := w (n+m)
  refine ⟨b,fun t l z => ?_⟩
  obtain ⟨j,u,d⟩ := h t l
  have small := e (p j) (by have := a.high_l j; omega)
  rw [Real.dist_eq,sub_zero] at small
  have c := adjacent_close_l q (a j (j+1) (by omega)) (a (j+1) (j+1+1) (by omega)) d z
    ((le_abs_self _).trans_lt small) (fun r => norm r z)
    (near j (by omega) z) (near (j+1) (by omega) z)
  exact c.trans_le (by linarith)

end
end YesMetaZFC.PeakLimits
