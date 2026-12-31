import PeakGuard

/-! # 有理有限支撑零列与两段趋零排列 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open VellemanReal

def pairs_l : Plan := Nat.rec 0 fun n m => m+(n+1)
theorem pairs_step_l (n : ℕ) : pairs_l (n+1) = pairs_l n+(n+1) := rfl
theorem pairs_start_l : Starts_l pairs_l :=
  ⟨rfl,fun n => by rw [pairs_step_l]; omega⟩

theorem left_twice_l (n : ℕ) : left_l n = 2*pairs_l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [split_l,peak_l,ih,pairs_step_l]
    omega

variable {V : Table I} {p q : Plan} {i n k : ℕ}

theorem raw_up_l (V : Table I) (h : i < k+1) (z : I) :
    series_l V (left_l k+i) z = height_l k * V k z := by
  rw [series_l,Nat.add_assoc,up_l V h,up_l V h.le,Nat.cast_succ,height_l]
  ring

theorem raw_down_l (V : Table I) (h : i < k+1) (z : I) :
    series_l V (peak_l k+i) z = -(height_l k * V k z) := by
  rw [series_l,Nat.add_assoc,down_l V h,down_l V h.le,Nat.cast_succ,height_l]
  ring

theorem raw_sign_l (V : Table I) (n : ℕ) :
    (∀ z, series_l V n z = height_l (owner_l n) * V (owner_l n) z) ∨
      (∀ z, series_l V n z = -(height_l (owner_l n) * V (owner_l n) z)) := by
  obtain ⟨l,r⟩ := where_l n
  have cut := split_l (owner_l n)
  have mid : peak_l (owner_l n) = left_l (owner_l n)+(owner_l n+1) := rfl
  by_cases a : n < peak_l (owner_l n)
  · left
    intro z
    have y := raw_up_l V (show n-left_l (owner_l n) < owner_l n+1 by omega) z
    rwa [Nat.add_sub_of_le l] at y
  right
  intro z
  have y := raw_down_l V (show n-peak_l (owner_l n) < owner_l n+1 by omega) z
  rwa [Nat.add_sub_of_le (le_of_not_gt a)] at y

theorem raw_null_l (bound : ∀ n z, |V n z| ≤ 1) :
    Uniform_l (series_l V) (fun _ => 0) := by
  intro ε pe
  obtain ⟨k,h⟩ := Metric.tendsto_atTop.mp decay_l ε pe
  refine ⟨left_l k,fun n l i => ?_⟩
  have big : k ≤ owner_l n := le_of_not_gt fun v =>
    (where_l n).2.not_ge ((starts_l.le_l v).trans l)
  have e := h _ big
  rw [Real.dist_eq,sub_zero] at e
  have small := (mul_le_of_le_one_right (abs_nonneg (height_l (owner_l n)))
    (bound (owner_l n) i)).trans_lt e
  rw [sub_zero]
  rcases raw_sign_l V n with a|a
  · rw [a,abs_mul]; exact small
  rw [a,abs_neg,abs_mul]
  exact small

theorem opposite_l (V : Table I) (h : Layout_l pairs_l p q) (n : ℕ) (i : I) :
    series_l V (q n) i = -(series_l V (p n) i) := by
  obtain ⟨k,l,r⟩ := h.1.index_l n
  obtain ⟨a,b⟩ := h.2 _ _ l r
  have v := pairs_step_l k
  have d := left_twice_l k
  have m : peak_l k = left_l k+(k+1) := rfl
  have size : n-pairs_l k < k+1 := by omega
  rw [show q n = peak_l k+(n-pairs_l k) by omega,
    show p n = left_l k+(n-pairs_l k) by omega,raw_down_l V size,raw_up_l V size]

theorem two_exists_l (bound : ∀ n z, |V n z| ≤ 1) :
    ∃ f, Good_l 2 f ∧ Uniform_l (read_l V f) (fun _ => 0) := by
  obtain ⟨p,q,h⟩ := layout_l pairs_start_l
  have early n : Pieces_l (Urn.Gone_l (sync_l p q) n) 2 := by
    obtain ⟨a,b,d,e⟩ := h.two_l n
    rw [e]
    exact two_count_l _ _ _
  have next n i : read_l V (sync_l p q) (n+1) i =
      read_l V (sync_l p q) n i + series_l V (sync_l p q n) i :=
    Finset.sum_range_succ _ _
  have even n i : read_l V (sync_l p q) (2*n) i = 0 := by
    induction n with
    | zero => simp [read_l]
    | succ n ih =>
      rw [show 2*n.succ = 2*n+1+1 by omega,next,next,ih,even_l,odd_l,opposite_l V h]
      ring
  refine ⟨sync_l p q,⟨h.pair_l.full_l,early⟩,fun ε pe => ?_⟩
  obtain ⟨N,y⟩ := raw_null_l bound ε pe
  refine ⟨2*N,fun t l i => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one t with v|v
  · rw [show t = 2*(t/2) by omega,even,sub_zero,abs_zero]
    exact pe
  rw [show t = 2*(t/2)+1 by omega,next,even,even_l,zero_add]
  exact y (p (t/2)) (by have := h.pair_l.up.high_l (t/2); omega) i

def RatValue_l (t : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = t

theorem circle_rat_l (t : ℝ) (ht : RatValue_l t) : RatValue_l (X_l t) ∧ RatValue_l (Y_l t) := by
  obtain ⟨q,rfl⟩ := ht
  let r := (1+q)/4
  refine ⟨⟨(1-r^2)/(1+r^2),?_⟩,⟨2*r/(1+r^2),?_⟩⟩ <;>
    simp [X_l,Y_l,param_l,r]

theorem height_rat_l (n : ℕ) : RatValue_l (height_l n) := by
  exact ⟨1/((n:ℚ)+1),by simp [height_l]⟩

theorem RatValue_l.zero_l : RatValue_l 0 := ⟨0,by simp⟩

theorem code_rat_l {s : ℕ → ℝ} (rat : RationalValues_l s) (c : Codes) (n : ℕ) (i : Cell) :
    RatValue_l (coded_l s c n i) := by
  unfold coded_l
  split
  · unfold row_l
    match i with
    | .inl 0 => exact (circle_rat_l _ (rat n)).1
    | .inl 1 => exact (circle_rat_l _ (rat n)).2
    | .inl (_+2) => exact RatValue_l.zero_l
    | .inr (d,j) =>
      rw [frame_l]
      split
      · exact height_rat_l _
      exact RatValue_l.zero_l
  unfold aux_l
  split
  · exact ⟨1,by simp⟩
  exact RatValue_l.zero_l

structure Fine_l (V : Table I) : Prop where
  finite : ∀ n, FiniteRow_l (series_l V n)
  rat : ∀ n i, RatValue_l (series_l V n i)
  small : Uniform_l (series_l V) (fun _ => 0)

theorem regular_l (finite : ∀ n, FiniteRow_l (V n)) (rat : ∀ n i, RatValue_l (V n i))
    (bound : ∀ n i, |V n i| ≤ 1) : Fine_l V := by
  refine ⟨fun n => ?_,fun n i => ?_,raw_null_l bound⟩
  · obtain ⟨S,a⟩ := finite (owner_l n)
    refine ⟨S,fun i out => ?_⟩
    rcases raw_sign_l V n with w|w <;> simp [w,a _ out]
  obtain ⟨r,h⟩ := rat (owner_l n) i
  obtain ⟨q,v⟩ := height_rat_l (owner_l n)
  rcases raw_sign_l V n with w|w
  · exact ⟨q*r,by rw [Rat.cast_mul,v,h,w]⟩
  exact ⟨-(q*r),by rw [Rat.cast_neg,Rat.cast_mul,v,h,w]⟩

theorem fine_code_l {s : ℕ → ℝ} (rat : RationalValues_l s) (c : Codes) :
    Fine_l (coded_l s c) :=
  regular_l (code_finite_l _ _) (code_rat_l rat _) (code_bound_l _ _)

end
end YesMetaZFC.PeakLimits
