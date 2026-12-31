import YesMetaZFC.Model.Forcing.Applications.Laver.Spectrum

/-! # 有限集理想与渐近密度零理想

在 [0, n) 上实际计数。用正整数倒数作为趋零测试，
无需给集合配备可判定性实例，也无需实数库。
-/

namespace YesMetaZFC.Model.Forcing.Laver

def finite_l : Ideal where
  small A := ∃ b, ∀ n, A n → n < b
  mono h := fun ⟨b, g⟩ => ⟨b, fun n x => g n (h n x)⟩
  join := by
    rintro A B ⟨b, g⟩ ⟨c, h⟩
    refine ⟨b+c, ?_⟩
    rintro n (x|x)
    · exact Nat.lt_of_lt_of_le (g n x) (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (h n x) (Nat.le_add_left _ _)
  single k := ⟨k+1, fun _ e => e.symm ▸ Nat.lt_succ_self k⟩
  proper := fun ⟨b, g⟩ => Nat.lt_irrefl b (g b trivial)

open scoped Classical

/-- 输入额外的可判定性时，计数本身可计算。 -/
def count_l (A : Nat → Prop) [DecidablePred A] (n : Nat) : Nat :=
  (List.range n).countP (fun i => decide (A i))

private theorem count_step_l (A : Nat → Prop) [DecidablePred A] (n : Nat) :
    count_l A (n+1) = count_l A n + if A n then 1 else 0 := by
  simp [count_l, List.range_succ, List.countP_append, List.countP_singleton]

private theorem count_mono_l {A B : Nat → Prop} [DecidablePred A] [DecidablePred B]
    (e : ∀ n, A n → B n) (n : Nat) : count_l A n ≤ count_l B n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [count_step_l, count_step_l]
    by_cases h : A n
    · simpa [h, e n h] using Nat.succ_le_succ ih
    · simp only [ite_eq_right h, Nat.add_zero]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem count_join_l (A B : Nat → Prop)
    [DecidablePred A] [DecidablePred B] [d : DecidablePred (fun i => A i ∨ B i)] (n : Nat) :
    @count_l (fun i => A i ∨ B i) d n ≤ count_l A n + count_l B n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [count_step_l, count_step_l, count_step_l]
    by_cases a : A n <;> by_cases b : B n <;> simp [a, b] <;> omega

/-- 对每个 k，最终 k 倍的计数严格小于区间长度。 -/
def DensityZero_l (A : Nat → Prop) : Prop :=
  ∀ k : Nat, ∃ N, ∀ n, N ≤ n → k * count_l A n < n

theoremₛ finite_zero_l {A : Nat → Prop} (h : finite_l.small A) : DensityZero_l A := by
  obtain ⟨b, g⟩ := h
  have lim (n : Nat) : count_l A n ≤ b := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      by_cases l : n < b
      · exact Nat.le_trans (List.countP_le_length (l := List.range (n+1)))
          (by rw [List.length_range]; exact l)
      · have ne : ¬ A n := fun x => l (g n x)
        rw [count_step_l, ite_eq_right ne, Nat.add_zero]
        exact ih
  intro k
  exact ⟨k*b+1, fun n l => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (lim n)) l⟩

def density_l : Ideal where
  small := DensityZero_l
  mono := by
    intro A B e h k
    obtain ⟨N, g⟩ := h k
    exact ⟨N, fun n l => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (count_mono_l e n)) (g n l)⟩
  join := by
    intro A B a b k
    obtain ⟨M, g⟩ := a (2*k)
    obtain ⟨N, h⟩ := b (2*k)
    refine ⟨M+N, ?_⟩
    intro n l
    have p := g n (by omega)
    have q := h n (by omega)
    have union := count_join_l A B (d := fun _ => Classical.propDecidable _) n
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k union)
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at p q
    omega
  single k := finite_zero_l (finite_l.single k)
  proper := by
    intro a
    obtain ⟨n, h⟩ := a 1
    have e : @count_l (fun _ => True) (fun _ => Classical.propDecidable _) n = n := by
      unfold count_l
      exact (List.countP_eq_length.mpr (by simp)).trans List.length_range
    have t := h n (Nat.le_refl _)
    rw [Nat.one_mul, e] at t
    exact Nat.lt_irrefl n t

/-- Fischer–Koelbing–Wohofsky 问题 7.18，正则开布尔值表述。 -/
theoremₛ density_spectrum_l {D : Type u} {lt : D → D → Prop} (r : Regular_l lt) :
    (∃ Y : Type v, (Tree.order_l density_l).AddsFresh_l lt Y) ↔ Omega_l lt :=
  spectrum_l density_l r

end YesMetaZFC.Model.Forcing.Laver
