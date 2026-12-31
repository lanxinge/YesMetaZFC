import YesMetaZFC.Model.SetTheory.Supertasks.MaskBalance

/-! # 截断后仍能使用的离散平方和估计

测试器可以为每个候选信号选择不同的前缀。把各信号截断、调正符号后，
利用展开整数平方的非负性，限制任意一个二值测试能辨认的信号个数。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Masks.Energy
open Urn Classical

abbrev Vector := Nat → Int
def sum_l (x : Vector) : Nat → Int
  | 0 => 0
  | n+1 => sum_l x n + x n

def dot_l (n : Nat) (x y : Vector) := sum_l (fun i => x i * y i) n

noncomputable def bit_l (P : Bits) (i : Nat) : Int := if P i then 1 else 0

theoremₛ sum_mono_l {x y : Vector} {n} (h : ∀ i, i < n → x i ≤ y i) :
    sum_l x n ≤ sum_l y n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [sum_l,sum_l]
    exact Int.add_le_add (ih (fun i v => h i (Nat.lt_succ_of_lt v))) (h n (Nat.lt_succ_self n))

theoremₛ sum_congr_l {x y : Vector} {n} (h : ∀ i, i < n → x i = y i) :
    sum_l x n = sum_l y n :=
  Int.le_antisymm (sum_mono_l (fun _ l => Int.le_of_eq (h _ l)))
    (sum_mono_l (fun _ l => Int.le_of_eq (h _ l).symm))

theoremₛ sum_const_l (a : Int) (n : Nat) : sum_l (fun _ => a) n = n*a := by
  induction n with
  | zero => simp [sum_l]
  | succ n ih => rw [sum_l,ih,Int.natCast_add]; grind

theoremₛ sum_add_l (x y : Vector) (n : Nat) :
    sum_l (fun i => x i + y i) n = sum_l x n + sum_l y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum_l,ih]; omega

theoremₛ sum_scale_l (a : Int) (x : Vector) (n : Nat) :
    sum_l (fun i => a * x i) n = a * sum_l x n := by
  induction n with
  | zero => simp [sum_l]
  | succ n ih => simp only [sum_l,ih,Int.mul_add]

theoremₛ sum_switch_l (x : Nat → Vector) (n m : Nat) :
    sum_l (fun i => sum_l (x i) m) n = sum_l (fun j => sum_l (fun i => x i j) n) m := by
  induction m with
  | zero => simp [sum_l,sum_const_l]
  | succ m ih =>
    simp only [sum_l]
    rw [sum_add_l,ih]

theoremₛ sum_bit_l (P : Bits) (n : Nat) : sum_l (bit_l P) n = tally_l P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_l,ih,tally_l,Int.natCast_add]
    by_cases p : P n <;> simp [bit_l,p]

theoremₛ sum_single_l (k m : Nat) :
    sum_l (bit_l (fun i => i = k)) m ≤ 1 := by
  have eq n : sum_l (bit_l (fun i => i = k)) n = if k < n then 1 else 0 := by
    induction n with
    | zero => simp [sum_l]
    | succ n ih =>
      rw [sum_l,ih,bit_l]
      split <;> split <;> split <;> omega
  rw [eq]
  split <;> omega

theoremₛ square_l (x : Int) : 0 ≤ x*x := by
  by_cases p : 0 ≤ x
  · exact Int.mul_nonneg p p
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theoremₛ pointwise_l {a : Int} (bin : a = 0 ∨ a = 1) (p s : Int) :
    4*p*(a*s) ≤ 4*p*p + s*s := by
  have h := square_l (2*p*a-s)
  have h' := square_l p
  have g := square_l s
  rcases bin with rfl | rfl <;> grind

def aggregate_l (V : Nat → Vector) (m i : Nat) := sum_l (fun j => V j i) m

theoremₛ dot_symm_l (n : Nat) (x y : Vector) : dot_l n x y = dot_l n y x :=
  sum_congr_l fun _ _ => Int.mul_comm _ _

theoremₛ dot_aggregate_l (n m : Nat) (T : Vector) (V : Nat → Vector) :
    dot_l n T (aggregate_l V m) = sum_l (fun j => dot_l n T (V j)) m := by
  unfold dot_l aggregate_l
  simp only [← sum_scale_l]
  exact sum_switch_l (fun i j => T i * V j i) n m

theoremₛ square_sum_l (n m : Nat) (V : Nat → Vector) :
    dot_l n (aggregate_l V m) (aggregate_l V m) =
      sum_l (fun j => sum_l (fun i => dot_l n (V j) (V i)) m) m := by
  rw [dot_aggregate_l]
  apply sum_congr_l
  intro j _
  exact (dot_symm_l n _ _).trans (dot_aggregate_l n m (V j) V)

theoremₛ square_bound_l (T : Bits) (p : Int) (s : Vector) (n : Nat) :
    4*p*dot_l n (bit_l T) s ≤ n*(4*p*p) + dot_l n s s := by
  have h : ∀ i, bit_l T i = 0 ∨ bit_l T i = 1 := by
    intro i
    by_cases a : T i <;> simp [bit_l,a]
  unfold dot_l
  rw [← sum_scale_l,← sum_const_l,← sum_add_l]
  exact sum_mono_l (fun i _ => pointwise_l (h i) p _)

private theorem row_bound_l (n m l : Nat) (cap : m*l ≤ n) (V : Nat → Vector)
    (j : Nat) (diag : dot_l n (V j) (V j) ≤ n)
    (small : ∀ i, i < m → i ≠ j → dot_l n (V j) (V i) ≤ l) :
    sum_l (fun i => dot_l n (V j) (V i)) m ≤ 2*n := by
  have up : sum_l (fun i => dot_l n (V j) (V i)) m ≤
      sum_l (fun i => (l : Int) + (n : Int)*bit_l (fun k => k = j) i) m := by
    apply sum_mono_l
    intro i im
    by_cases eq : i = j
    · subst i
      simp only [bit_l,ite_true,Int.mul_one]
      omega
    · simp only [bit_l,eq,ite_false,Int.mul_zero,Int.add_zero]
      exact small _ im eq
  rw [sum_add_l,sum_const_l,sum_scale_l] at up
  have cnt := Int.mul_le_mul_of_nonneg_left (sum_single_l j m) (Int.natCast_nonneg n)
  have bound := (Int.ofNat_le.mpr cap)
  rw [Int.natCast_mul] at bound
  omega

/-- 同一层 m 个候选。只有被测试器识别的 j 才给 V j 非零向量。
每行的总内积至多 2n，故识别数不超过 2p²。 -/
theoremₛ energy_l {n m l p : Nat} (nz : 0 < n) (cap : m*l ≤ n)
    (T A : Bits) (V : Nat → Vector)
    (quiet : ∀ j, j < m → ¬ A j → ∀ x, V j x = 0)
    (diag : ∀ j, j < m → dot_l n (V j) (V j) ≤ n)
    (small : ∀ j, j < m → ∀ i, i < m → i ≠ j → dot_l n (V j) (V i) ≤ l)
    (hit : ∀ j, j < m → A j → (n : Int) ≤ (p : Int)*dot_l n (bit_l T) (V j)) :
    tally_l A m ≤ 2*p*p := by
  let s := aggregate_l V m
  have upper : dot_l n s s ≤ 2*(n : Int)*tally_l A m := by
    rw [square_sum_l,← sum_bit_l,← sum_scale_l]
    apply sum_mono_l
    intro j jm
    by_cases a : A j
    · simp only [bit_l,a,ite_true,Int.mul_one]
      exact row_bound_l n m l cap V j (diag j jm) (small j jm)
    · simp only [bit_l,a,ite_false,dot_l,quiet j jm a,Int.zero_mul,
        Int.mul_zero,sum_const_l,Int.le_refl]
  have lower : (n : Int)*tally_l A m ≤ (p : Int)*dot_l n (bit_l T) s := by
    rw [dot_aggregate_l,← sum_bit_l,← sum_scale_l,← sum_scale_l]
    apply sum_mono_l
    intro j jm
    by_cases a : A j
    · simp only [bit_l,a,ite_true,Int.mul_one]
      exact hit j jm a
    · simp only [bit_l,a,ite_false,dot_l,quiet j jm a,Int.mul_zero,sum_const_l,Int.le_refl]
  have square := square_bound_l T p s n
  have last : (n : Int) * tally_l A m ≤ n * (2 * (p : Int) * p) := by
    have norm : (n : Int)*(4*p*p) = 2*(n * (2 * (p : Int) * p)) := by grind
    rw [norm,Int.mul_assoc 4] at square
    rw [Int.mul_assoc 2] at upper
    omega
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul]
  exact Int.le_of_mul_le_mul_left last (by omega)

end YesMetaZFC.SetTheory.Supertasks.Masks.Energy
