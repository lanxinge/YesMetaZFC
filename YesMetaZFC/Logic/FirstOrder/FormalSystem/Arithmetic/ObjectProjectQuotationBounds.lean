import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectCodeBounds
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectProjectQuotationDerives

/-! # 结构配对与固定长度列表的单调性 -/
namespace YesMetaZFC.Automation.ObjectCodeBounds
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofCode
open ObjectHorn
set_option autoImplicit false

theoremₛ pair_mono {a b c d} (ha : a ≤ c) (hb : b ≤ d) :
    godel_pair_value a b ≤ godel_pair_value c d := by
  by_cases hShell : max a b < max c d
  · exact Nat.le_trans (Nat.le_of_lt (godel_pair_value_lt_max_succ_square a b))
      (Nat.le_trans (Nat.pow_le_pow_left hShell 2) (max_square_le_godel_pair_value c d))
  · -- 同一平方壳层中只需比较偏移量。
    have offset (x y : Nat) : godel_pair_value x y =
        max x y ^ 2 + x + (if x < y then 0 else y) := by
      unfold godel_pair_value
      split
      · rw [Nat.max_eq_right (by omega), Nat.add_zero]
      · rw [Nat.max_eq_left (by omega)]
    rw [offset a b, offset c d, show max a b = max c d by omega]
    split <;> split <;> omega

inductive CoordinateLe : List Nat → List Nat → Prop where
  | nil : CoordinateLe [] []
  | cons {a b : Nat} {as bs : List Nat} (head : a ≤ b) (tail : CoordinateLe as bs) :
      CoordinateLe (a :: as) (b :: bs)

theoremₛ list_mono {left right} (h : CoordinateLe left right) :
    listValue left ≤ listValue right := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hHead _ ih => balance [Nat.add_le_add_right, pair_mono, Nat.le_refl]

theoremₛ node_mono (tag : Nat) .. (h) :
    nodeValue tag left ≤ nodeValue tag right :=
  Nat.add_le_add_right (pair_mono (Nat.le_refl tag) (list_mono h)) 1

end YesMetaZFC.Automation.ObjectCodeBounds

/-! # quotation 转换的输入中间码可由最终输出界定 -/
namespace YesMetaZFC.Automation.ObjectProjectQuotation
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofT NatPacket IntrinsicQuotation ProofCode
open ObjectHorn ObjectCodeBounds
set_option autoImplicit false

private theoremₛ cons_tail (head tail : Nat) :
    tail < godel_pair_value 1 (godel_pair_value head tail) + 1 := by
  exact Nat.lt_succ_of_le (Nat.le_trans (right_le_godel_pair_value head tail)
    (right_le_godel_pair_value _ _))

private theoremₛ atom_le (tag : Nat) (children : List Tree) :
    treeValue (.node tag children) ≤ treeValue (atom tag children) := by
  by_cases h2 : tag = 2
  · subst tag
    simp only [atom, ite_true, treeValue_node, List.map_cons]
    balance [Nat.add_le_add_right, pair_mono, Nat.le_refl, Nat.le_of_lt, cons_tail]
  · by_cases h11 : tag = 11
    · subst tag
      simp only [atom, h2, ite_false, ite_true, treeValue_node, List.map_cons]
      let rest := listValue (children.map treeValue)
      let next := godel_pair_value 1 (godel_pair_value 4 rest) + 1
      have hTail : rest < next := cons_tail 4 rest
      have hLarge : 12 ≤ next :=
        Nat.le_trans (by decide : 12 ≤ godel_pair_value 1 (godel_pair_value 4 0) + 1)
          (Nat.succ_le_succ (pair_mono (Nat.le_refl 1) (pair_mono (Nat.le_refl 4) (Nat.zero_le rest))))
      change godel_pair_value 11 rest + 1 ≤ godel_pair_value 2 next + 1
      exact Nat.le_trans (godel_pair_value_lt_max_succ_square 11 rest)
        (Nat.le_trans (Nat.pow_le_pow_left (by omega : max 11 rest + 1 ≤ max 2 next) 2)
          (Nat.le_trans (max_square_le_godel_pair_value 2 next) (Nat.le_succ _)))
    · simp [atom, h2, h11]

theoremₛ run_le (input : Tree) : ∀ output, run input = some output → treeValue input ≤ treeValue output := by
  refine run_induct (fun p x => treeValue p ≤ treeValue x) ?_ ?_ ?_ ?_ input
  · exact fun _ _ => Nat.le_refl _
  · exact fun k xs _ => atom_le k xs
  · exact fun k _ _ _ hp => node_mono k (.cons hp .nil)
  · exact fun k _ _ _ _ _ hl hr => node_mono k (.cons hl (.cons hr .nil))

end YesMetaZFC.Automation.ObjectProjectQuotation
