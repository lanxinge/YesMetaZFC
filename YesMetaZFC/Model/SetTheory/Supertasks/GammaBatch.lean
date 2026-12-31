import YesMetaZFC.Model.SetTheory.Supertasks.GammaResidues

/-! # 二次命中可同时处理一批目标

模数直接取成整个字母表的大小。命中一个余数后，把同一排的
位置均分给 2^t 个目标。每个正确地址都能给它们各提供一个完整区间。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Urn Masks Classical
universe u

def address_l (a : Nat) (g : Plan) (t j : Nat) := alphabet_l (t+a)*j + g (t+a)
def cell_l (t j m : Nat) := row_l t (2^t*j+m)

defₛ Copies_l (a : Nat) (x f g : Plan) :=
  Often_l fun t => Often_l fun j =>
    f (address_l a g t j) = x (address_l a g t j)

variable {I : Type u} {t s j k m z : Nat}

theoremₛ HitsAll_l.copies_l {F : I → Plan} (hit : HitsAll_l F alphabet_l)
    (a : Nat) (x : Plan) (fit : ∀ n, x n < alphabet_l n) :
    ∃ i j, Copies_l a x (F i) (F j) := by
  obtain ⟨i,h⟩ := hit x fit
  obtain ⟨r,p⟩ := Classical.axiomOfChoice fun u =>
    good_residue_l h (show 0 < alphabet_l u from Nat.two_pow_pos _)
  obtain ⟨j,u⟩ := hit r (fun _ => (p _).1)
  refine ⟨i,j,fun b => ?_⟩
  obtain ⟨n,l,e⟩ := u (b+a)
  refine ⟨n-a,by omega,?_⟩
  simp only [address_l,Nat.sub_add_cancel (by omega : a ≤ n),e]
  exact (p n).2

theoremₛ Hit_l.copies_l (hit : Hit_l I alphabet_l)
    (a : Nat) (x : I → Plan) (fit : ∀ i n, x i n < alphabet_l n) :
    ∃ f g, ∀ i, Copies_l a (x i) f g := by
  obtain ⟨f,h⟩ := hit x fit
  obtain ⟨r,p⟩ := Classical.axiomOfChoice fun i => Classical.axiomOfChoice fun u =>
    good_residue_l (h i) (show 0 < alphabet_l u from Nat.two_pow_pos _)
  obtain ⟨g,u⟩ := hit r (fun _ _ => (p _ _).1)
  refine ⟨f,g,fun i b => ?_⟩
  obtain ⟨n,l,e⟩ := u i (b+a)
  refine ⟨n-a,by omega,?_⟩
  simp only [address_l,Nat.sub_add_cancel (by omega : a ≤ n),e]
  exact (p i n).2

theoremₛ cell_unique_l (a : m < 2^t) (b : z < 2^s)
    (e : cell_l t j m = cell_l s k z) : t = s ∧ j = k ∧ m = z := by
  obtain ⟨rfl,f⟩ := row_unique_l e
  have g := congrArg (· % (2^t)) f
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at g
  rw [g] at f
  exact ⟨rfl,Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.add_right_cancel f),g⟩

theoremₛ cell_large_l (t j m : Nat) : j < cell_l t j m ∧ m < cell_l t j m :=
  let h := row_large_l t (2^t*j+m)
  have l := Nat.le_mul_of_pos_left j (Nat.two_pow_pos t)
  ⟨Nat.lt_of_le_of_lt (Nat.le_trans l (Nat.le_add_right _ _)) h,
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h⟩

theoremₛ cell_stop_l (p : 0 < j) (q : m < 2^t) :
    stop_l (cell_l t j m) ≤ 2^(2^(2*t+4)*j) := by
  have pos := Nat.mul_pos (Nat.two_pow_pos t) p
  apply Nat.le_trans (stop_row_le_l t (j := 2^t*j+m) (by omega))
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [show 2*t+4 = (t+3)+(t+1) by omega,Nat.pow_add 2 (t+3) (t+1),Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have bound := Nat.le_mul_of_pos_right (2^t) p
  rw [Nat.pow_succ,Nat.mul_comm (2^t) 2,Nat.mul_assoc]
  omega

theoremₛ twice_le_l (n : Nat) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := Nat.lt_two_pow_self (n := n)
    rw [Nat.pow_succ]
    omega

/-- 第 t 排各格的右端都落在地址 n 可以编码的二维历程表内。
后续把 d 取成 K+5，预留容纳第三个下标及球号的空间。 -/
theoremₛ cell_fits_l {d : Nat} (pd : 0 < d) (g : Plan) (p : 0 < j) (q : m < 2^t) :
    stop_l (cell_l t j m) ≤ 2^(address_l (d+4) g t j / d) := by
  apply Nat.le_trans (cell_stop_l p q)
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply (Nat.le_div_iff_mul_le pd).mpr
  rw [Nat.mul_right_comm]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_right
  have h := twice_le_l (t+(d+4))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

end YesMetaZFC.SetTheory.Supertasks.Gamma
