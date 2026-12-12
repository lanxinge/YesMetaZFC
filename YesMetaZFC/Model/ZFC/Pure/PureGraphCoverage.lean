import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SymbolTable
import YesMetaZFC.Model.Interpretation.RelationalInheritance

/-! # 由符号表上的限制相等证明旧图保持

只记录原先已覆盖的分量，逐点结论由符号编号的往返定理恢复。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
open Nonlogical.BasicSetTheory SyntaxDecode SyntaxEncode
open _root_.YesMetaZFC.Automation.RelationalTranslation
set_option autoImplicit false
universe u
variable {α : Type} {β : α → Type u}

def restrict_graphs (xs : Array α) (p q : α → Bool) (f : ∀ a, β a) :=
  xs.toList.map fun a => if p a then some (q a, (⟨a, f a⟩ : Sigma β)) else none

private theorem keep_m (xs : Array α) (idx : α → Nat)
    (round : ∀ a, xs[idx a]? = some a)
    (p q : α → Bool) (f g : ∀ a, β a)
    (h : restrict_graphs xs p q g = restrict_graphs xs p p f) :
    ∀ a, p a = true → q a = true ∧ g a = f a := by
  intro a ha
  have ha' : xs.toList[idx a]? = some a := by simpa only [Array.getElem?_toList] using round a
  have hm := List.mem_of_getElem? ha'
  have e := List.map_inj_left.mp h a hm
  simp only [ha, ite_true, Option.some.injEq, Prod.mk.injEq] at e
  exact ⟨e.1, eq_of_heq (Sigma.mk.inj e.2).2⟩

/-- 只比较原公式使用的函数或关系，不对新符号施加约束。 -/
theorem agree_m (xs : Array α) (idx : α → Nat) (round : ∀ a, xs[idx a]? = some a)
    {p : α → Bool} {f g : ∀ a, β a}
    (h : restrict_graphs xs p p g = restrict_graphs xs p p f) :
    ∀ a, p a = true → g a = f a :=
  fun a ha => (keep_m xs idx round p p f g h a ha).2

/-- 在更新表中，单行就是该符号的义务，多行依次取合取。 -/
def Rows (P : α → Prop) : List α → Prop
  | [] => True
  | [a] => P a
  | a :: b :: l => P a ∧ Rows P (b :: l)

theorem Rows.at_mem {P : α → Prop} {l : List α} (h : Rows P l)
    {a : α} (ha : a ∈ l) : P a := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    cases l with
    | nil =>
      obtain rfl := List.mem_singleton.mp ha
      exact h
    | cons c l =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact ih h.2 ha

/-- 忽略正被修改的行，余下的分量必须逐项相同。 -/
def outside (xs : Array α) (changed : α → Bool) (f : ∀ a, β a) :=
  restrict_graphs xs (fun a => !changed a) (fun a => !changed a) f

theorem outside_m {xs : Array α} {idx : α → Nat} (round : ∀ a, xs[idx a]? = some a)
    {changed : α → Bool} {f g : ∀ a, β a} (same : outside xs changed f = outside xs changed g)
    (a : α) (ha : changed a = false) : f a = g a :=
  agree_m xs idx round same a (by simp only [ha, Bool.not_false])

/-- 沿用前一阶段的逐符号证明，只为列出的变动行提供新证明。 -/
theorem update_m [DecidableEq α] {xs : Array α} {idx : α → Nat}
    (round : ∀ a, xs[idx a]? = some a) (edits : List α) {P Q : α → Prop}
    (old : ∀ a, P a)
    (same : outside (β := fun _ => Prop) xs edits.contains Q = outside xs edits.contains P)
    (new : Rows Q edits) : ∀ a, Q a := by
  intro a
  by_cases ha : a ∈ edits
  · exact new.at_mem ha
  · exact (outside_m round same a (by simp [ha])).mpr (old a)

/-- 两次表相等同时给出旧覆盖的保持及其上各分量的图相等。 -/
theorem extend_m {τ : Signature.{0,0,0}} {I : Interpretation signature τ}
    {f : (s : FunctionSymbol) → Formula τ [] (I.sort (signature.funcCodomain s) :: (signature.funcDomain s).map I.sort)}
    {r : (s : RelationSymbol) → Formula τ [] ((signature.relDomain s).map I.sort)}
    {p p' : FunctionSymbol → Bool} {q q' : RelationSymbol → Bool}
    (hf : restrict_graphs functionSymbols p p' f = restrict_graphs functionSymbols p p I.function)
    (hr : restrict_graphs relationSymbols q q' r = restrict_graphs relationSymbols q q I.relation) :
    CoveredExtension I f r p q p' q' :=
  ⟨keep_m functionSymbols _ function_roundtrip _ _ _ _ hf,
   keep_m relationSymbols _ relation_roundtrip _ _ _ _ hr⟩

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
