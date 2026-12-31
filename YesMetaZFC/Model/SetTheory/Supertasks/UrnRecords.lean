import YesMetaZFC.Model.SetTheory.Supertasks.UrnSwitches

/-! # 任意可数列变动日程的有限记录

一份记录容纳三重有限下标，分别为清单号、观察长度减一、操作位置。
到球速度给出球号的共同上界，裁剪对实际读取的项无影响。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
open Masks Gamma Classical

abbrev Requests := Nat → Nat → Plan

def side_l (K n : Nat) := 2^(n/(K+5))
def base_l (K b : Nat) := (K+1)*b
def line_l (K b : Nat) (r : Plan) :=
  pack_l (base_l K b) (fun i => r i % base_l K b) b
def rowCode_l (K b : Nat) (H : Nat → Plan) :=
  pack_l ((base_l K b)^b) (fun i => line_l K b (H (i+1))) b
def table_l (K b : Nat) (G : Requests) :=
  pack_l (((base_l K b)^b)^b) (fun i => rowCode_l K b (G i)) b

def note_l (K : Nat) (G : Requests) (n : Nat) :=
  if K+5 ≤ n then table_l K (side_l K n) G else 0

variable {K b n : Nat} {G H : Requests}

theoremₛ base_pos_l (K : Nat) (p : 0 < b) : 0 < base_l K b :=
  Nat.mul_pos (Nat.zero_lt_succ _) p

theoremₛ line_lt_l (K : Nat) (p : 0 < b) (r : Plan) :
    line_l K b r < (base_l K b)^b :=
  pack_lt_l (fun _ => Nat.mod_lt _ (base_pos_l K p)) _

theoremₛ row_lt_l (K : Nat) (p : 0 < b) (H : Nat → Plan) :
    rowCode_l K b H < ((base_l K b)^b)^b :=
  pack_lt_l (fun _ => line_lt_l _ p _) _

theoremₛ table_lt_l (K : Nat) (p : 0 < b) (G : Requests) :
    table_l K b G < (((base_l K b)^b)^b)^b :=
  pack_lt_l (fun _ => row_lt_l _ p _) _

theoremₛ size_l (K : Nat) (h : K+5 ≤ n) :
    let b := side_l K n
    (((base_l K b)^b)^b)^b ≤ alphabet_l n := by
  let m := n/(K+5)
  have pos : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < K+5)).mpr (by simpa)
  have low := Nat.le_mul_of_pos_right (K+1) pos
  have lim := Nat.mul_div_le n (K+5)
  change (K+5)*m ≤ n at lim
  have high : K+1+m+m+m+m ≤ n := by
    rw [show K+5=K+1+4 by omega,Nat.add_mul] at lim
    omega
  dsimp only
  rw [← Nat.pow_mul,← Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
  rw [← Nat.pow_mul,alphabet_l]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have z : base_l K (side_l K n) ≤ 2^(K+1+m) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
  refine Nat.le_trans (Nat.mul_le_mul_right _ z) ?_
  change 2^(K+1+m)*(2^m*(2^m*2^m)) ≤ 2^n
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theoremₛ note_lt_l (K : Nat) (G : Requests) (n : Nat) : note_l K G n < alphabet_l n := by
  unfold note_l
  split
  · next h => exact Nat.lt_of_lt_of_le (table_lt_l K (Nat.two_pow_pos _) G) (size_l _ h)
  exact Nat.two_pow_pos _

private theorem clip_l {f : Plan} (h : Legal_l K f) {i} (l : i < b) :
    f i % base_l K b = f i := by
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le (h.2 i) (Nat.mul_le_mul (Nat.le_succ _) l)

theoremₛ table_eq_l (p : 0 < b) (e : table_l K b G = table_l K b H)
    {m N : Nat} (a : m < b) (l : 0 < N) (v : N ≤ b)
    (f : Legal_l K (G m N)) (g : Legal_l K (H m N)) : Agree_l N (G m N) (H m N) := by
  unfold table_l at e
  have row := packed_eq_l (fun _ => row_lt_l _ p _) (fun _ => row_lt_l _ p _) e m a
  unfold rowCode_l at row
  have line := packed_eq_l (fun _ => line_lt_l _ p _) (fun _ => line_lt_l _ p _) row
    (N-1) (by omega)
  rw [Nat.sub_add_cancel l] at line
  unfold line_l at line
  intro i h
  have ib := Nat.lt_of_lt_of_le h v
  have d := packed_eq_l (fun _ => Nat.mod_lt _ (base_pos_l _ p))
    (fun _ => Nat.mod_lt _ (base_pos_l _ p)) line i ib
  rwa [clip_l f ib,clip_l g ib] at d

def addr_l (K : Nat) (g : Plan) (t j : Nat) := address_l (K+5+4) g t j

theoremₛ read_table_l {m t j : Nat} {g : Plan}
    (p : 0 < j) (u : m < 2^t) (e : note_l K G (addr_l K g t j) = note_l K H (addr_l K g t j))
    (f : ∀ i n, Legal_l K (G i n)) (y : ∀ i n, Legal_l K (H i n)) :
    let N := stop_l (cell_l t j m)
    Agree_l N (G m N) (H m N) := by
  have n := cell_fits_l (d := K+5) (by omega) g p u
  have a := Nat.lt_of_lt_of_le (Nat.lt_trans (cell_large_l t j m).2 (stop_large_l _)) n
  have high : K+5 ≤ addr_l K g t j := by
    have l := Nat.lt_two_pow_self (n := t+(K+5+4))
    have s := Nat.lt_two_pow_self (n := 2^(t+(K+5+4)))
    have v := Nat.le_mul_of_pos_right (alphabet_l (t+(K+5+4))) p
    unfold addr_l address_l
    unfold alphabet_l at v ⊢
    omega
  rw [note_l,note_l,ite_eq_left high,ite_eq_left high] at e
  exact table_eq_l (Nat.two_pow_pos _) e a (Nat.two_pow_pos _) n (f _ _) (y _ _)

end YesMetaZFC.SetTheory.Supertasks.Urn.FreeTime
