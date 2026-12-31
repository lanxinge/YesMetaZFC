import YesMetaZFC.Model.SetTheory.Supertasks.MaskEnergy

/-! # 二进制各位的符号列在任意前缀上的相关界 -/
namespace YesMetaZFC.SetTheory.Supertasks.Masks.Energy
open Urn Classical

/-- 第 0 列恒为正，第 j+1 列取自位置序号的第 j 个二进制位。 -/
def sign_l : Nat → Vector
  | 0, _ => 1
  | 1, i => if i%2 = 0 then 1 else -1
  | k+2, i => sign_l (k+1) (i/2)

theoremₛ sign_value_l (j i : Nat) : sign_l j i = 1 ∨ sign_l j i = -1 := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    match j with
    | 0 => exact Or.inl rfl
    | 1 => rw [sign_l]; split <;> simp
    | j+2 => exact ih (j+1) (Nat.lt_succ_self _) _

theoremₛ product_unit_l (i j n : Nat) :
    -1 ≤ sign_l i n * sign_l j n ∧ sign_l i n * sign_l j n ≤ 1 := by
  rcases sign_value_l i n with a | a <;> rcases sign_value_l j n with b | b <;>
    rw [a,b] <;> decide

private theorem even_l (j : Nat) (ne : j ≠ 1) (n : Nat) :
    sign_l j (2*n) = sign_l (j-1) n ∧ sign_l j (2*n+1) = sign_l (j-1) n := by
  match j with
  | 0 => exact ⟨rfl,rfl⟩
  | 1 => exact (ne rfl).elim
  | k+2 =>
    simp only [sign_l,show 2*n/2 = n by omega,show (2*n+1)/2 = n by omega]
    exact ⟨rfl,rfl⟩

private theorem alternating_l (j : Nat) (ne : j ≠ 1) (n : Nat) :
    -1 ≤ dot_l n (sign_l 1) (sign_l j) ∧ dot_l n (sign_l 1) (sign_l j) ≤ 1 := by
  have cancel k : dot_l (2*k) (sign_l 1) (sign_l j) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold dot_l at *
      rw [show 2*(k+1) = 2*k+1+1 by omega,sum_l,sum_l,ih,(even_l j ne k).1,(even_l j ne k).2]
      simp only [sign_l,show 2*k%2 = 0 by omega,show ¬(2*k+1)%2 = 0 by omega,ite_true,ite_false]
      grind
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with a | a
  · rw [a,cancel]
    omega
  · let k := n/2
    have step : dot_l (2*k+1) (sign_l 1) (sign_l j) =
        dot_l (2*k) (sign_l 1) (sign_l j) + sign_l 1 (2*k)*sign_l j (2*k) := rfl
    rw [a,step,cancel,Int.zero_add]
    exact product_unit_l _ _ _

private theorem scale_l {i j} (p : i ≠ 1) (q : j ≠ 1) (n : Nat) :
    dot_l (2*n) (sign_l i) (sign_l j) =
      2*dot_l n (sign_l (i-1)) (sign_l (j-1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold dot_l at *
    rw [show 2*(n+1) = 2*n+1+1 by omega,sum_l,sum_l,ih,sum_l,
      (even_l i p n).1,(even_l i p n).2,(even_l j q n).1,(even_l j q n).2]
    omega

/-- 第一列和任意两个不同二进制位统一处理。对所有标准前缀 n 同时成立。 -/
theoremₛ correlation_l {k i j : Nat} (a : i ≤ k) (b : j ≤ k) (ne : i ≠ j) (n : Nat) :
    -((2^k : Nat) : Int) < dot_l n (sign_l i) (sign_l j) ∧ dot_l n (sign_l i) (sign_l j) < (2^k : Nat) := by
  induction k generalizing i j n with
  | zero => omega
  | succ k ih =>
    have p := Nat.lt_two_pow_self (n := k+1)
    by_cases u : i = 1
    · subst i
      have h := alternating_l j (Ne.symm ne) n
      omega
    by_cases v : j = 1
    · subst j
      rw [dot_symm_l]
      have h := alternating_l i u n
      omega
    let m := n/2
    have h := ih (i := i-1) (j := j-1) (by omega) (by omega) (by omega) m
    have e := scale_l u v m
    rw [Nat.pow_succ]
    rcases (show n = 2*m ∨ n = 2*m+1 by unfold m; omega) with eq | eq
    · rw [eq]
      omega
    · have step : dot_l (2*m+1) (sign_l i) (sign_l j) =
          dot_l (2*m) (sign_l i) (sign_l j) + sign_l i (2*m)*sign_l j (2*m) := rfl
      rw [eq,step]
      have z := product_unit_l i j (2*m)
      omega

def cut_l (v : Vector) (m : Nat) (a : Int) (i : Nat) : Int := if i < m then a * v i else 0

theoremₛ cut_dot_l (v w : Vector) {m n} (l : m ≤ n) (a : Int) :
    dot_l n v (cut_l w m a) = a * dot_l m v w := by
  induction l with
  | refl =>
    unfold dot_l
    rw [← sum_scale_l]
    apply sum_congr_l
    intro i lt
    simp only [cut_l,lt,ite_true]
    grind
  | @step k l ih =>
    unfold dot_l at *
    rw [sum_l,ih]
    simp [cut_l,Nat.not_lt_of_ge l]

theoremₛ double_cut_l (v w : Vector) {j k n} (a b : Int) (jn : j ≤ n) (kn : k ≤ n) :
    dot_l n (cut_l v j a) (cut_l w k b) = b*(a*dot_l (min j k) v w) := by
  rcases Nat.le_total j k with l | l
  · rw [cut_dot_l _ _ kn,dot_symm_l,cut_dot_l _ _ l,dot_symm_l,Nat.min_eq_left l]
  · rw [dot_symm_l,cut_dot_l _ _ jn,dot_symm_l,cut_dot_l _ _ l,Nat.min_eq_right l]
    grind

defₛ Candidate_l (v : Vector) (n j : Nat) : Prop :=
  ∃ t, t ≤ n ∧ ∃ a : Int, (a = 1 ∨ a = -1) ∧ v = cut_l (sign_l j) t a

theoremₛ Candidate_l.diag_l {v n i} (h : Candidate_l v n i) : dot_l n v v ≤ n := by
  obtain ⟨t,l,a,unit,rfl⟩ := h
  have e : dot_l t (sign_l i) (sign_l i) = t := by
    unfold dot_l
    have u : sum_l (fun _ => 1) t = t := by rw [sum_const_l,Int.mul_one]
    refine Eq.trans ?_ u
    apply sum_congr_l
    intro j _
    rcases sign_value_l i j with e | e <;> rw [e] <;> decide
  rw [double_cut_l _ _ _ _ l l,Nat.min_self,e]
  rcases unit with rfl | rfl <;> omega

theoremₛ Candidate_l.cross_l {v w n i j k} (s : Candidate_l v n i) (t : Candidate_l w n j)
    (a : i ≤ k) (b : j ≤ k) (ne : i ≠ j) : dot_l n v w ≤ (2^k : Nat) := by
  obtain ⟨p,l,u,eu,rfl⟩ := s
  obtain ⟨q,r,z,ez,rfl⟩ := t
  have h := correlation_l a b ne (min p q)
  rw [double_cut_l _ _ _ _ l r]
  rcases eu with rfl | rfl <;> rcases ez with rfl | rfl <;> omega

end YesMetaZFC.SetTheory.Supertasks.Masks.Energy
