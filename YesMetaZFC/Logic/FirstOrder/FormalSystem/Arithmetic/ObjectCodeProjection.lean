import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectCodeBounds

/-! # 结构行码的计算投影

投影对所有自然数有定义；其规范性定理仅在相应构造子处使用。
它们提供递归检查的元层秩，不给对象公式增加新的函数符号。
-/
namespace YesMetaZFC.Automation.ObjectCodeProjection
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofCode
open ObjectHorn
set_option autoImplicit false

noncomputable def tag (input : Nat) : Nat := (godel_unpair_value (input - 1)).1
noncomputable def payload (input : Nat) : Nat := (godel_unpair_value (input - 1)).2
noncomputable def head (input : Nat) : Nat := (godel_unpair_value (payload input)).1
noncomputable def tail (input : Nat) : Nat := (godel_unpair_value (payload input)).2
noncomputable def get (input : Nat) : Nat → Nat
  | 0 => head input
  | n + 1 => get (tail input) n
noncomputable def field (input index : Nat) : Nat := get (payload input) index

@[simp] theoremₛ tag_node (tagValue : Nat) (fields : List Nat) :
    tag (nodeValue tagValue fields) = tagValue := by
  exact congrArg Prod.fst (godel_unpair_value_pair tagValue (listValue fields))

@[simp] theoremₛ payload_node (tagValue fields) :
    payload (nodeValue tagValue fields) = listValue fields := by
  exact congrArg Prod.snd (godel_unpair_value_pair tagValue (listValue fields))

@[simp] theoremₛ head_cons (first : Nat) (rest : List Nat) :
    head (listValue (first :: rest)) = first := by
  exact (congrArg (fun pair : Nat × Nat => (godel_unpair_value pair.2).1)
    (godel_unpair_value_pair 1 (godel_pair_value first (listValue rest)))).trans
      (congrArg Prod.fst (godel_unpair_value_pair first (listValue rest)))

@[simp] theoremₛ tail_cons (first rest) :
    tail (listValue (first :: rest)) = listValue rest := by
  exact (congrArg (fun pair : Nat × Nat => (godel_unpair_value pair.2).2)
    (godel_unpair_value_pair 1 (godel_pair_value first (listValue rest)))).trans
      (congrArg Prod.snd (godel_unpair_value_pair first (listValue rest)))

@[simp] theoremₛ get_zero (first rest) :
    get (listValue (first :: rest)) 0 = first := by balance [head_cons]

@[simp] theoremₛ get_succ (first rest) (index : Nat) :
    get (listValue (first :: rest)) (index + 1) = get (listValue rest) index := by
  exact congrArg (fun code => get code index) (tail_cons first rest)

@[simp] theoremₛ field_node (tagValue fields index) :
    field (nodeValue tagValue fields) index = get (listValue fields) index := by
  exact congrArg (fun input : Nat => get input index) (payload_node tagValue fields)

theoremₛ node_field_lt (tagValue fields) (value : Nat) (h : value ∈ fields) :
    value < nodeValue tagValue fields := by
  balance [Nat.lt_succ_of_le, Nat.le_trans, ObjectCodeBounds.list_field_le, right_le_godel_pair_value]

theoremₛ head_lt_cons (first rest : Nat) :
    first < godel_pair_value 1 (godel_pair_value first rest) + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (left_le_godel_pair_value _ _) (right_le_godel_pair_value _ _))

theoremₛ tail_lt_cons (first rest) :
    rest < godel_pair_value 1 (godel_pair_value first rest) + 1 := by
  balance [Nat.lt_succ_of_le, Nat.le_trans, right_le_godel_pair_value]

end YesMetaZFC.Automation.ObjectCodeProjection
