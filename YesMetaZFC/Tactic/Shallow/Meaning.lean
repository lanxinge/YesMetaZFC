import YesMetaZFC.Tactic.Shallow.Layout

/-! # 将同一份一阶陈述读作当前模型中的 Lean 目标 -/
namespace YesMetaZFC.Tactic.Shallow
open Lean Meta SetTheory SetTheory.Shallow

abbrev Row := Std.HashMap Nat Expr

structure Bindings where
  model : Expr
  interp : Option Expr
  values : Row

def Atom.meaning (a : Atom) (b : Bindings) : MetaM Expr := do
  let xs := a.ids.map fun i => b.values[i]!
  if a.rel == .eq then return ← mkEq xs[0]! xs[1]!
  if a.rel.pair then
    let some v := b.interp | throwError "缺少有序对解释"
    return ← mkAppM a.rel.head (#[v] ++ xs)
  if [.mem, .sub, .disj, .union, .singleton, .power].contains a.rel then
    return ← mkAppM a.rel.head (#[b.model] ++ xs)
  mkAppM a.rel.head xs

partial def Statement.meaning (b : Bindings) : Statement → MetaM Expr
  | .atom a => a.meaning b
  | .neg p => return mkNot (← p.meaning b)
  | .conj p q => return mkAnd (← p.meaning b) (← q.meaning b)
  | .disj p q => return mkApp2 (mkConst ``Or) (← p.meaning b) (← q.meaning b)
  | .imp p q => do mkArrow (← p.meaning b) (← q.meaning b)
  | .iff p q => return mkApp2 (mkConst ``Iff) (← p.meaning b) (← q.meaning b)
  | .plain all i body => do
    withLocalDeclD `x (← mkAppM ``Structure.Domain #[b.model]) fun x => do
      let r ← body.meaning {b with values := b.values.insert i x}
      if all then mkForallFVars #[x] r
      else mkAppM ``Exists #[← mkLambdaFVars #[x] r]
  | .quant all i a body => do
    withLocalDeclD `x (← inferType b.values[a]!) fun x => do
      let e ← mkAppM ``Structure.mem #[b.model,x,b.values[a]!]
      let r ← body.meaning {b with values := b.values.insert i x}
      if all then mkForallFVars #[x] (← mkArrow e r)
      else mkAppM ``Exists #[← mkLambdaFVars #[x] (mkAnd e r)]
  | .value i test body => do
    withLocalDeclD `y (← mkAppM ``Structure.Domain #[b.model]) fun y => do
      let b := {b with values := b.values.insert i y}
      let e ← test.meaning b
      mkAppM ``Exists #[← mkLambdaFVars #[y] (mkAnd e (← body.meaning b))]

end YesMetaZFC.Tactic.Shallow
