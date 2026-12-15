import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornValues

/-! # 有限结构码的统一数值上界 -/
namespace YesMetaZFC.Automation.ObjectCodeBounds
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofCode
open ObjectHorn
set_option autoImplicit false

theoremₛ pair_succ_bound (base left right : Nat) (hBase : 2 ≤ base) (hLeft : left ≤ base) (hRight : right ≤ base) :
    godel_pair_value left right + 1 ≤ base ^ 4 := by
  have hSquare : base + 1 ≤ base ^ 2 := by
    have h := Nat.mul_le_mul_left base hBase
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    omega
  calc
    godel_pair_value left right + 1 ≤ (max left right + 1) ^ 2 :=
      godel_pair_value_lt_max_succ_square left right
    _ ≤ (base + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (base ^ 2) ^ 2 := Nat.pow_le_pow_left hSquare 2
    _ = base ^ 4 := (Nat.pow_mul base 2 2).symm

/-- 一个非空列表节点经过内外两次配数，合成一次十六次幂界。 -/
theorem cons_bound {b x y : Nat} (hb : 2 ≤ b) (hx : x ≤ b) (hy : y ≤ b) :
    godel_pair_value 1 (godel_pair_value x y) + 1 ≤ b ^ 16 := by
  have hp := pair_succ_bound b x y hb hx hy
  have hb' : 2 ≤ b ^ 4 := Nat.le_trans hb (Nat.le_pow (by decide))
  rw [show 16 = 4 * 4 from rfl, Nat.pow_mul]
  exact pair_succ_bound _ _ _ hb' (by omega) (Nat.le_of_succ_le hp)

theoremₛ list_bound (base hBase) (values : List Nat)
    (hValues : ∀ value, value ∈ values → value ≤ base) :
    listValue values ≤ base ^ (16 ^ values.length) := by
  induction values with
  | nil =>
    change 1 ≤ base ^ (16 ^ 0)
    exact Nat.one_le_pow _ _ (by omega)
  | cons head tail ih =>
    have hb : base ≤ base ^ (16 ^ tail.length) := Nat.le_pow (Nat.pow_pos (by decide))
    rw [List.length_cons, Nat.pow_succ, Nat.pow_mul]
    exact cons_bound (Nat.le_trans hBase hb)
      (Nat.le_trans (hValues head List.mem_cons_self) hb)
      (ih (fun x hx => hValues x (List.mem_cons_of_mem head hx)))

theoremₛ list_field_le (values) (value : Nat) (h : value ∈ values) : value ≤ listValue values := by
  induction h with
  | head =>
    exact Nat.le_trans (left_le_godel_pair_value _ _)
      (Nat.le_trans (right_le_godel_pair_value _ _) (Nat.le_succ _))
  | tail _ _ ih =>
    exact Nat.le_trans ih (Nat.le_trans (right_le_godel_pair_value _ _)
      (Nat.le_trans (right_le_godel_pair_value _ _) (Nat.le_succ _)))

theoremₛ node_field_le (tag : Nat) (values value h) :
    value ≤ nodeValue tag values := by
  balance [Nat.le_trans, (list_field_le values value h), right_le_godel_pair_value, Nat.le_succ]

end YesMetaZFC.Automation.ObjectCodeBounds
