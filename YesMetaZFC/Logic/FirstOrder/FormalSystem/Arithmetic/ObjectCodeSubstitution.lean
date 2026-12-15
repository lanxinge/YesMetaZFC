import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectCodeInstantiation
import YesMetaZFC.Logic.FirstOrder.Derivation.Substitution.Algebra
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SyntaxTransformKernel

/-! # 参数化项码与类型化代入的交换

一个项／参数列遍历统一处理弱化及复合项的码等式，不展开具体数值编码。
-/
namespace YesMetaZFC.Automation.ObjectCodeInstantiation
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem Logic.FirstOrder.Nonlogical.BasicSetTheory
set_option autoImplicit false
universe u
variable {α : Type u}

mutual
theoremₛ term_mapped (node : Nat → List α → α) (source target : Nat → α)
    {sb sf tb tf : SetContext} (b : VariableSubstitution signature sb tb tf) (f : VariableSubstitution signature sf tb tf)
    (hb : ∀ {sort} (entry : Variable sb sort), term node target (b entry) = node 0 [node entry.index []])
    (hf : ∀ {sort} (entry : Variable sf sort), term node target (f entry) = source entry.index)
    {sort : SetSort} : (input : Term signature sb sf sort) →
      term node target (input.substituteMapped b f) = term node source input
  | .bvar entry => hb entry
  | .fvar entry => hf entry
  | .app symbol args => congrArg (fun xs => node 2 (node symbol.ctorIdx [] :: xs))
      (arguments_mapped node source target b f hb hf args)

theoremₛ arguments_mapped (node source target)
    {sb sf tb tf sorts : SetContext} (b f hb hf) :
    (input : Arguments signature sb sf sorts) →
      arguments node target (input.substituteMapped b f) = arguments node source input
  | .nil => rfl
  | .cons head tail => congr (congrArg List.cons (term_mapped node source target b f hb hf head))
      (arguments_mapped node source target b f hb hf tail)
end

theoremₛ term_embedBoundClosed (node) (values : Nat → α)
    {free} (bound : SetContext) (input : SetOpenTerm free) :
    term node values (input.embedBoundClosed bound) = term node values input := by
  rw [← ProofT.SyntaxSubstitution.closed_term_substitute_id VariableSubstitution.empty input]
  exact term_mapped node values values VariableSubstitution.empty VariableSubstitution.freeId
    (by intro sort entry; cases entry) (fun _ => rfl) input

private theoremₛ boundLift_id_code (node : Nat → List α → α) (values : Nat → α) (bound free : SetContext) :
    ∀ depth {sort} (entry : Variable (ProofT.SyntaxTransform.extend bound depth) sort),
      term node values (ProofT.SyntaxTransform.boundLift
        (VariableSubstitution.boundId : VariableSubstitution signature bound bound free) depth entry) =
        node 0 [node entry.index []] := by
  intro depth sort entry
  rw [ProofT.SyntaxTransform.boundLift_id]
  rfl

/-- 变量像的合同覆盖全部 binder 深度，公式仅作一次结构遍历。 -/
theoremₛ formula_mapped_of_depth (node source target)
    .. (b f)
    (hb : ∀ depth {sort} (entry : Variable (ProofT.SyntaxTransform.extend sb depth) sort),
      term node target (ProofT.SyntaxTransform.boundLift b depth entry) = node 0 [node entry.index []])
    (hf : ∀ depth {sort} (entry : Variable sf sort),
      term node target (ProofT.SyntaxTransform.freeLift f depth entry) = source entry.index)
    (depth : Nat) (input : SetFormula (ProofT.SyntaxTransform.extend sb depth) sf) :
    formula node target (input.substituteMapped (ProofT.SyntaxTransform.boundLift b depth)
      (ProofT.SyntaxTransform.freeLift f depth)) = formula node source input := by
  match input with
  | .falsum | .truth => rfl
  | .rel symbol args =>
    exact congrArg (fun fields => node 2 (node symbol.ctorIdx [] :: fields))
      (arguments_mapped node source target _ _ (hb depth) (hf depth) args)
  | .equal left right =>
    exact congr (congrArg (fun a b => node 3 [a, b])
        (term_mapped node source target _ _ (hb depth) (hf depth) left))
      (term_mapped node source target _ _ (hb depth) (hf depth) right)
  | .neg body =>
    exact congrArg (fun code => node 4 [code])
      (formula_mapped_of_depth node source target b f hb hf depth body)
  | .conj left right | .disj left right | .imp left right | .iff left right =>
    exact congr (congrArg (fun a b => node _ [a, b])
        (formula_mapped_of_depth node source target b f hb hf depth left))
      (formula_mapped_of_depth node source target b f hb hf depth right)
  | .forallE .set body | .existsE .set body =>
    exact congrArg (fun code => node _ [code])
      (formula_mapped_of_depth node source target b f hb hf (depth + 1) body)
termination_by sizeOf input

/-- 无自由 bound 槽的替换项穿过量词后，参数化码保持不变。 -/
theoremₛ formula_substituteFree (node source target)
    {sf tf : SetContext} (f : VariableSubstitution signature sf [] tf)
    (hf : ∀ {sort} (entry : Variable sf sort), term node target (f entry) = source entry.index)
    (input : SetOpenFormula sf) :
    formula node target (input.substituteFree f) = formula node source input := by
  apply formula_mapped_of_depth node source target VariableSubstitution.boundId f
    (boundLift_id_code node target [] tf) _ 0 input
  intro depth sort entry
  cases sort
  have he : ProofT.SyntaxTransform.freeLift f depth entry =
      (f entry).embedBoundClosed (ProofT.SyntaxTransform.extend [] depth) := by
    induction depth with
    | zero => rfl
    | succ depth ih =>
      change (ProofT.SyntaxTransform.freeLift f depth entry).weakenBound SetSort.set =
        ((f entry).embedBoundClosed (ProofT.SyntaxTransform.extend [] depth)).weakenBound SetSort.set
      rw [ih]
  rw [he, term_embedBoundClosed]
  exact hf entry

theoremₛ binary_template (node values)
    (template : ProofT.FormulaTemplate.Binary) {free} (left right : SetOpenTerm free) :
    formula node values (template left right) =
      formula node (prepend (term node values left) (fun _ => term node values right)) template.body := by
  let fs : VariableSubstitution signature [.set,.set] [] free :=
    VariableSubstitution.cons left (VariableSubstitution.cons right VariableSubstitution.empty)
  have he : (VariableSubstitution.empty : VariableSubstitution signature [] [] free) =
      (fun {s} => VariableSubstitution.boundId (sort := s)) := by funext s x; cases x
  change formula node values (template.body.substituteMapped VariableSubstitution.empty fs) = _
  rw [he]
  apply formula_substituteFree node _ _ fs _ template.body
  intro sort entry
  cases entry with
  | here => rfl
  | there entry => cases entry with
    | here => rfl
    | there entry => cases entry

theoremₛ term_weakenFree (node values) (first : α)
    {bound free} (input : SetTerm bound free) :
    term node (prepend first values) (input.weakenFree SetSort.set) = term node values input := by
  change term node (prepend first values)
    (input.renameMapped VariableRenaming.id (VariableRenaming.weaken SetSort.set)) = _
  rw [← Term.substituteMapped_of_renaming]
  exact term_mapped node values (prepend first values) VariableSubstitution.boundId
    (VariableSubstitution.of_renaming (VariableRenaming.weaken SetSort.set))
    (fun _ => rfl) (fun _ => rfl) input

theoremₛ term_weakenBound (node values)
    {free} (input) :
    term node values (input.weakenBound SetSort.set) = term node values input := by
  change term node values
    (input.renameMapped (VariableRenaming.weaken SetSort.set) VariableRenaming.id) = _
  rw [← Term.substituteMapped_of_bound_renaming]
  exact term_mapped node values values
    (VariableSubstitution.of_bound_renaming (VariableRenaming.weaken SetSort.set)) VariableSubstitution.freeId
    (by intro sort entry; cases entry) (fun _ => rfl) input

/-- 自由重命名只改变数码环境；bound 编号保持不变。 -/
theoremₛ formula_renamed (node source target)
    {bound sf tf : SetContext} (f : VariableRenaming sf tf)
    (hf : ∀ {sort} (entry : Variable sf sort), target (f entry).index = source entry.index)
    (input : SetFormula bound sf) :
    formula node target (input.renameMapped VariableRenaming.id f) = formula node source input := by
  rw [← Formula.substituteMapped_of_renaming]
  apply formula_mapped_of_depth node source target VariableSubstitution.boundId
    (VariableSubstitution.of_renaming (bound := bound) f)
    (boundLift_id_code node target bound tf) _ 0 input
  intro depth sort entry
  have he : ProofT.SyntaxTransform.freeLift (VariableSubstitution.of_renaming (bound := bound) f) depth entry = .fvar (f entry) := by
    induction depth with
    | zero => rfl
    | succ depth ih =>
      change (ProofT.SyntaxTransform.freeLift (VariableSubstitution.of_renaming (bound := bound) f) depth entry).weakenBound SetSort.set = _
      rw [ih]
      rfl
  rw [he]
  exact hf entry

theoremₛ formula_weakenFree (node values first)
    {bound free} (input : SetFormula bound free) :
    formula node (prepend first values) (input.weakenFree SetSort.set) = formula node values input :=
  formula_renamed node values (prepend first values)
    (VariableRenaming.weaken SetSort.set) (fun _ => rfl) input

end YesMetaZFC.Automation.ObjectCodeInstantiation
