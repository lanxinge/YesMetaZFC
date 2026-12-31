import YesMetaZFC.Model.SetTheory.Supertasks.Lamp

/-! # 芝诺路程、汤姆孙灯与时间平均

总时间定为 1。从第 n 个切换点开始，之后 m 段分别按剩余时间的
1/2、1/4、…、1/2^m 计。数值均以 2^m 为分母，直接证明任意精度的估计。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Dyadic

def parts_l : Nat → Nat
  | 0 => 0
  | n+1 => 2^n + parts_l n

def lit_l (x : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | n, m+1 => x n * 2^m + lit_l x (n+1) m

/-- 有限段总和与终点的距离恰为一个当前单位。 -/
theoremₛ rest_l (n : Nat) : parts_l n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parts_l,Nat.pow_succ]; omega

theoremₛ not_arrived_l (n : Nat) : parts_l n < 2^n := rest_l n ▸ Nat.lt_succ_self _

/-- 给定精度 1/k，从第 k 步起剩余路程都更小。 -/
theoremₛ zeno_l (k : Nat) :
    ∃ b, ∀ n, b ≤ n → k * (2^n - parts_l n) < 2^n := by
  refine ⟨k,fun n l => ?_⟩
  have h := rest_l n
  rw [show 2^n - parts_l n = 1 by omega,Nat.mul_one]
  exact Nat.lt_of_le_of_lt l Nat.lt_two_pow_self

theoremₛ threshold_l :
    (∀ n, parts_l n ≠ 2^n) ∧ ∀ k, ∃ b, ∀ n, b ≤ n → k * (2^n - parts_l n) < 2^n :=
  ⟨fun n => Nat.ne_of_lt (not_arrived_l n),zeno_l⟩

/-- 在开关点开始观测余下时间，灯亮的极限占比为 (1+n%2)/3。 -/
theoremₛ tail_identity_l (n m : Nat) :
    3*lit_l Lamp.alt_l n m + (1+(n+m)%2) = (1+n%2)*2^m := by
  induction m generalizing n with
  | zero => simp [lit_l]
  | succ m ih =>
    have t := ih (n+1)
    rw [show n+1+m = n+(m+1) by omega] at t
    rw [lit_l,Nat.pow_succ]
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with p | p
    · rw [show (n+1)%2 = 1 by omega] at t
      unfold Lamp.alt_l at *
      rw [p]
      omega
    · rw [show (n+1)%2 = 0 by omega] at t
      unfold Lamp.alt_l at *
      rw [p]
      omega

theoremₛ tail_precision_l (k : Nat) :
    ∃ b, ∀ n m, b ≤ m →
      3*lit_l Lamp.alt_l n m ≤ (1+n%2)*2^m ∧
      k*((1+n%2)*2^m - 3*lit_l Lamp.alt_l n m) < 3*2^m := by
  refine ⟨k,fun n m l => ?_⟩
  have h := tail_identity_l n m
  have e : (1+n%2)*2^m - 3*lit_l Lamp.alt_l n m ≤ 2 := by omega
  have b := Nat.mul_le_mul_left k e
  have v := Nat.lt_two_pow_self (n := m)
  omega

/-- 即使把状态换成余下时间的平均值，也有两个不同的聚点。 -/
theoremₛ two_tails_l (b : Nat) :
    ∃ i j, b ≤ i ∧ b ≤ j ∧ 1+i%2 = 1 ∧ 1+j%2 = 2 :=
  ⟨2*b,2*b+1,by omega,by omega,by omega,by omega⟩

theoremₛ lit_shift_l (x : Plan) (n m : Nat) :
    lit_l x n (m+1) = 2*lit_l x n m + x (n+m) := by
  induction m generalizing n with
  | zero => simp [lit_l]
  | succ m ih =>
    have t := ih (n+1)
    rw [show n+1+m = n+(m+1) by omega] at t
    rw [lit_l,t,lit_l,Nat.pow_succ,← Nat.mul_assoc _ _ 2]
    omega

theoremₛ lit_bound_l {x : Plan} (bits : Yablo.Bit_l x) (n m : Nat) : lit_l x n m < 2^m := by
  induction m generalizing n with
  | zero => exact Nat.zero_lt_succ _
  | succ m ih =>
    have l := ih (n+1)
    have b := bits n
    rw [lit_l,Nat.pow_succ]
    rcases (show x n = 0 ∨ x n = 1 by omega) with e | e <;> simp only [e,Nat.zero_mul,Nat.one_mul] <;>
      omega

/-- 一次跳变就在相邻两个余段平均值中造成至少 1/4 的差异，
任意相同的有限观察深度 m+2 都保留这个差异。 -/
theoremₛ jump_l {x : Plan} (bits : Yablo.Bit_l x) {n} (ne : x n ≠ x (n+1)) (m : Nat) :
    lit_l x n (m+2) + 2^m ≤ lit_l x (n+1) (m+2) ∨
    lit_l x (n+1) (m+2) + 2^m ≤ lit_l x n (m+2) := by
  have a := bits n
  have b := bits (n+1)
  have t := bits (n+1+(m+1))
  have lo := lit_bound_l bits (n+1+1) m
  have last := lit_shift_l x (n+1) (m+1)
  rw [last,lit_l,lit_l,Nat.pow_succ]
  rcases (show (x n = 0 ∧ x (n+1) = 1) ∨ (x n = 1 ∧ x (n+1) = 0) by omega) with h | h <;>
    simp only [h.1,h.2,Nat.zero_mul,Nat.one_mul] <;> omega

theoremₛ stable_lit_l {x : Plan} {k} (s : Lamp.Still_l x k) {n} (l : k ≤ n) (m : Nat) :
    lit_l x n m = x k * parts_l m := by
  induction m generalizing n with
  | zero => simp [lit_l,parts_l]
  | succ m ih =>
    rw [lit_l,parts_l,ih (Nat.le_succ_of_le l),s _ l,Nat.mul_add]

theoremₛ quarter_iff_l {x : Plan} (bits : Yablo.Bit_l x) :
    Lamp.Stable_l x ↔ ∃ b, ∀ n, b ≤ n → ∃ m,
      lit_l x n (m+2) + 2^m > lit_l x (n+1) (m+2) ∧
      lit_l x (n+1) (m+2) + 2^m > lit_l x n (m+2) := by
  constructor
  · rintro ⟨b,s⟩
    refine ⟨b,fun n v => ⟨0,?_⟩⟩
    rw [stable_lit_l s v,stable_lit_l s (Nat.le_succ_of_le v)]
    omega
  · rintro ⟨b,test⟩
    refine ⟨b,fun n l => ?_⟩
    induction l with
    | refl => rfl
    | @step k v ih =>
      obtain ⟨m,h,g⟩ := test k v
      by_cases e : x k = x (k+1)
      · exact e.symm.trans ih
      · rcases jump_l bits e m with t | t <;> omega

end YesMetaZFC.SetTheory.Supertasks.Dyadic
