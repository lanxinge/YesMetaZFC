import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalDyadic

/-! # 与调和权重相配的重排级数判据

每一个二进尺度上取未来最小余量与尺度本身的较小者，乘以该尺度末权重。
这些代价的前缀和无界，恰好等价于通过单侧受限的排列任意改和。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M]

def cap_l (g : Plan) : Plan := fun n => min n (g n)
defₛ Diverges_l (z : Nat → M) := ∀ t : M, ∃ n, t < total_l z n

variable {w : Nat → M} {A b g : Plan} {S : M}

theoremₛ bracket_l (e : Best_l b A) (f : Floor_l b g)
    (dec : Decreases_l w) (half : Halves_l w) (k : Nat) :
    let P := level_l w (Jumps_l A)
    P k ≤ budget_l w (cap_l g) k ∧
      budget_l w (cap_l g) k ≤ P (k+1)+P (k+1) := by
  constructor
  · apply budget_le_l dec
    rw [e.count_l]
    exact (e.bounds_l f _).2
  have low := (e.bounds_l f (2^(k+1))).1
  rw [Nat.pow_succ,show 2^k*2/2=2^k by omega] at low
  have u := budget_le_l (A := cap_l g) (B := fun n => A (n*2)) (k := k) dec
    (by simpa only [cap_l,Nat.pow_succ] using low)
  refine Std.le_trans u (Std.le_of_eq ?_)
  dsimp only [level_l,budget_l]
  rw [e.count_l,Nat.pow_succ 2 k,double_l half k]

theoremₛ first_bound_l (e : Best_l b A) (f : Floor_l b g)
    (dec : Decreases_l w) (half : Halves_l w) (k : Nat) :
    let Z := total_l (budget_l w (cap_l g)) (k+1)
    mass_l w (Jumps_l A) (2^k) ≤ Z+Z := by
  let P := level_l w (Jumps_l A)
  have mono := total_le_l (a := P) (c := budget_l w (cap_l g)) (n := k+1)
    (fun j _ => (bracket_l e f dec half j).1)
  have pos : 0 ≤ total_l P k := by
    rw [← total_zero_l (M := M) k]
    exact total_le_l fun _ _ => level_pos_l dec _ _
  have le : mass_l w (Jumps_l A) (2^k) ≤ total_l P (k+1)+P k :=
    (compare_l dec half _ _).1
  have next : total_l P (k+1) = total_l P k+P k := rfl
  dsimp only
  grind

theoremₛ second_bound_l (e : Best_l b A) (f : Floor_l b g)
    (dec : Decreases_l w) (half : Halves_l w) (k : Nat) :
    let Z := mass_l w (Jumps_l A) (2^k)
    total_l (budget_l w (cap_l g)) k ≤ (Z+Z)+(Z+Z) := by
  let P := level_l w (Jumps_l A)
  have le n : total_l (budget_l w (cap_l g)) n ≤ total_l P (n+1)+total_l P (n+1) := by
    induction n with
    | zero =>
      have pos : 0 ≤ P 0 := level_pos_l dec _ _
      simp only [total_l]
      grind
    | succ n ih =>
      have b : budget_l w (cap_l g) n ≤ P (n+1)+P (n+1) := (bracket_l e f dec half n).2
      rw [total_l.eq_2 (budget_l w (cap_l g)),total_l.eq_2 P (n+1)]
      grind
  let Z := mass_l w (Jumps_l A) (2^k)
  have bound : total_l P (k+1)+P k ≤ Z+Z := (compare_l dec half _ _).2
  have pos : 0 ≤ P k := level_pos_l dec _ _
  have x := le k
  change total_l _ k ≤ (Z+Z)+(Z+Z)
  grind

theoremₛ condensed_l (e : Best_l b A) (f : Floor_l b g)
    (dec : Decreases_l w) (half : Halves_l w) :
    Unlimited_l w (Jumps_l A) ↔ Diverges_l (budget_l w (cap_l g)) := by
  constructor
  · intro high t
    obtain ⟨k,h⟩ := high (t+t)
    have pos : Positive_l w (Jumps_l A) := fun _ _ => dec.nonneg_l _
    have v := pos.le_l (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
    have s := first_bound_l e f dec half k
    exact ⟨k+1,by grind⟩
  intro high t
  obtain ⟨k,h⟩ := high ((t+t)+(t+t))
  have v := second_bound_l e f dec half k
  exact ⟨2^k,by grind⟩

/-- 取 w(i)=1/(i+1)，每项代价即 min(1,g(2^k)/2^k)。
该判据只需原交错级数收敛，不预设其极限的解析表达式。 -/
theoremₛ harmonic_scale_l (f : Floor_l b g) (front : Front_l b)
    (shrink : Shrink_l M) (arch : Arch_l M) (dec : Decreases_l w) (comp : Comparable_l w)
    (half : Halves_l w) (conv : Limit_l (total_l (alternating_l w)) S) (T : M) :
    Attains_l b (alternating_l w) T ↔ T = S ∨ Diverges_l (budget_l w (cap_l g)) := by
  obtain ⟨A,e⟩ := best_l b
  rw [alternating_iff_l e front shrink arch dec comp conv,condensed_l e f dec half]

end YesMetaZFC.SetTheory.Supertasks.Arrival
