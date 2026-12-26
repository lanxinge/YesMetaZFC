import YesMetaZFC.Tactic.Shallow.Layout
import YesMetaZFC.SetTheory.Shallow.Formula

/-! # 将已解释的数学陈述交给 set_predicate
每个输入有自己的载体守卫，每个非平凡运算都需要一个真实的对象，不把像集存在性推给调用者。
-/
namespace YesMetaZFC.Tactic.Shallow
open Lean SetTheory Definitional.Project SetTheory.Shallow

def Relation.reader : Relation → Name
  | .plainPred _ sat | .selected _ sat => sat
  | .binary => ``binary_sat_l
  | .assoc => ``assoc_sat_l
  | .comm => ``comm_sat_l
  | .unit => ``unit_sat_l
  | .leftInv => ``left_inv_sat_l
  | .eval₂ => ``eval₂_sat_l
  | .pre => ``pre_sat_l
  | .part => ``part_sat_l
  | .preserves => ``preserves_sat_l
  | .reflects => ``reflects_sat_l
  | .rel => ``rel_sat_l
  | .mem => ``Formula.satisfies_mem_iff
  | .sub => ``subset_sat_l
  | .disj => ``Formula.satisfies_isDisjoint_iff
  | .eq => ``Formula.satisfies_extensionalEq_iff_eq
  | .nonempty => ``nonempty_sat_l
  | .fn => ``Formula.satisfies_isFunctionFromTo_iff
  | .inj => ``Formula.satisfies_isInjective_iff
  | .surj => ``Formula.satisfies_isSurjectiveOnto_iff
  | .edge => ``Formula.satisfies_orderedPairMem_iff
  | .inter => ``inter_sat_l
  | .union => ``Formula.satisfies_isUnionOfTwo_iff
  | .diff => ``diff_sat_l
  | .power => ``Formula.satisfies_isPowerSet_iff
  | .image => ``image_sat_l
  | .preimage => ``preimage_sat_l
  | .singleton => ``Formula.satisfies_isSingleton_iff
  | .empty => ``empty_sat_l
  | .identity => ``identity_sat_l
  | .constant => ``constant_sat_l
  | .inverse => ``reverse_sat_l
  | .comp => ``comp_sat_l

abbrev Body := TSyntax `setFormula

def Plan.id (p : Plan) (i : Nat) : Ident := mkIdent (p.label (p.reference i))

inductive Context where
  | main | schema | delta
  deriving BEq

def Atom.syntaxFor (p : Plan) (a : Atom) (sep : Context := .main) : MacroM Body := do
  let f := mkIdent (if sep == .delta && a.rel == .edge then ``InnerModel.rd_entry0_sat_l else a.rel.reader)
  let ts ← a.ids.mapM fun i => do
    let x := p.id i
    `(setTerm| $x:ident)
  if sep != .main && a.rel == .mem then return ← `(setFormula| $(ts[0]!):setTerm ∈ $(ts[1]!):setTerm)
  if sep != .main && a.rel == .sub then return ← `(setFormula| $(ts[0]!):setTerm ⊆ $(ts[1]!):setTerm)
  if sep != .main && a.rel == .eq then return ← `(setFormula| $(ts[0]!):setTerm = $(ts[1]!):setTerm)
  `(setFormula| $f:ident($ts:setTerm,*))

def Statement.syntaxFor (p : Plan) (sep : Context) : Statement → MacroM Body
  | .atom a => a.syntaxFor p sep
  | .neg a => do `(setFormula| ¬ $(← a.syntaxFor p sep))
  | .conj a b => do `(setFormula| $(← a.syntaxFor p sep) ∧ $(← b.syntaxFor p sep))
  | .disj a b => do `(setFormula| $(← a.syntaxFor p sep) ∨ $(← b.syntaxFor p sep))
  | .imp a b => do `(setFormula| $(← a.syntaxFor p sep) → $(← b.syntaxFor p sep))
  | .iff a b => do `(setFormula| $(← a.syntaxFor p sep) ↔ $(← b.syntaxFor p sep))

  | .plain all i body => do
    let x := p.id i
    if all then `(setFormula| ∀ $x:ident, $(← body.syntaxFor p sep))
    else `(setFormula| ∃ $x:ident, $(← body.syntaxFor p sep))
  | .quant all i a body => do
    let x := p.id i
    let y := p.id a
    let s ← `(setTerm| $y:ident)
    if all then `(setFormula| ∀ $x:ident ∈ $s, $(← body.syntaxFor p sep))
    else `(setFormula| ∃ $x:ident ∈ $s, $(← body.syntaxFor p sep))
  | .value i a body => do
    let y := p.id i
    let e ← a.syntaxFor p sep
    `(setFormula| ∃ $y:ident, $e ∧ $(← body.syntaxFor p sep))

def Plan.formula (p : Plan) : MacroM Body := do
  let mut body ← p.output.syntaxFor p .main
  for j in (p.premises false).reverse do
    let h ← (p.statement p.assumptions[j]!).syntaxFor p .main
    body ← `(setFormula| $h → $body)
  for i in p.inputs.reverse do
    for condition in (p.conditions i).reverse do
      let h ← condition.syntaxFor p
      body ← `(setFormula| $h → $body)
  let xs := p.inputs.map p.id
  if xs.isEmpty then Macro.throwError "没有可解释的原生参数"
  `(setFormula| ∀ $xs:ident*, $body)

end YesMetaZFC.Tactic.Shallow
