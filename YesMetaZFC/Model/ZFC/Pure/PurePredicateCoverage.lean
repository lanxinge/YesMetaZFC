import YesMetaZFC.Model.ZFC.Pure.PureGraphCoverage
import YesMetaZFC.Model.Interpretation.PredicateExpansion

/-! # 递归谓词的局部验证

替换正确性和正性传递共用原子替换的选择函数。未选关系按限制表相等处理，
选中关系的证明按符号编号排列。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
open Nonlogical.BasicSetTheory SyntaxDecode SyntaxEncode
open _root_.YesMetaZFC.Automation.PredicateExpansion
set_option autoImplicit false
universe u

private theorem selected_m {P : RelationSymbol → Prop} {s : RelationSymbol → Bool}
    (new : Rows P (relationSymbols.toList.filter s)) (a : RelationSymbol) (ha : s a = true) :
    P a := by
  apply new.at_mem
  exact List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? (relation_roundtrip a)), ha⟩

/-- 分别检查语法替换和关系解释的未选行，避免对每个符号展开整个模型的满足关系。 -/
theorem atom_m {M : Structure.{0,0,0,u} signature} {b d : SortContext signature}
    (s : RelationSymbol → Bool) (env : Env M b d)
    (p : ∀ r, Arguments signature b d (signature.relDomain r) → Formula signature b d)
    (q : Relations M)
    (hp : outside relationSymbols s p = outside relationSymbols s (fun r a => Formula.rel r a))
    (hq : outside relationSymbols s q = outside relationSymbols s M.relInterp)
    (new : Rows (fun r => ∀ a, (p r a).satisfies env ↔ q r (a.eval env)) (relationSymbols.toList.filter s)) :
    ∀ r a, (p r a).satisfies env ↔ q r (a.eval env) := by
  intro r
  cases h : s r with
  | true => exact selected_m new r h
  | false =>
    rw [outside_m relation_roundtrip hp r h, outside_m relation_roundtrip hq r h]
    exact fun _ => Iff.rfl

/-- 比较两组关系赋值时，只需核验选中行的逐点等价。 -/
theorem rel_iff_m {δ : RelationSymbol → Type u} (s : RelationSymbol → Bool)
    {f g : ∀ a, δ a → Prop}
    (same : outside relationSymbols s f = outside relationSymbols s g)
    (new : Rows (fun a => ∀ v, f a v ↔ g a v) (relationSymbols.toList.filter s)) :
    ∀ a v, f a v ↔ g a v := by
  intro a
  cases ha : s a with
  | false => rw [outside_m relation_roundtrip same a ha]; exact fun _ => Iff.rfl
  | true => exact selected_m new a ha

/-- 未选关系相同，选中关系单调，故正公式对整组关系单调。 -/
theorem positive_m {M : Structure.{0,0,0,u} signature} (s : RelationSymbol → Bool)
    (f g : Relations M)
    (same : outside relationSymbols s f = outside relationSymbols s g)
    (new : Rows (fun a => ∀ v, f a v → g a v) (relationSymbols.toList.filter s))
    {bound free : SortContext signature} (env : Env M bound free) (φ : Formula signature bound free)
    (h : positive s φ = true) : evaluate f env φ → evaluate g env φ := by
  refine_balance [monotone]
  · intro a
    cases ha : s a with
    | false => rw [outside_m relation_roundtrip same a ha]; exact fun _ => id
    | true => exact selected_m new a ha
  · intro a ha
    rw [outside_m relation_roundtrip same a ha]
    exact fun _ => Iff.rfl

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
