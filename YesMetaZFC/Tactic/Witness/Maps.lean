import YesMetaZFC.Tactic.Witness

/-!
# 模型内的映射

复合按纸面顺序写成 `h ∘ g ∘ f`，证据按作用顺序给出。两个名字要求各段单射，
三个名字给出函数和完整的逐点刻画。命名子式可以保留需要单独使用的中间图。
-/

namespace YesMetaZFC.SetTheory.Witness
open Lean Elab Meta Tactic

syntax "obtainₛ " rcasesPat ", " rcasesPat (", " rcasesPat)? " := " "⟪" witnessMap "⟫"
  (" using " term:max)? (&" via " term,+)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $f:rcasesPat, $h:rcasesPat $[, $r:rcasesPat]? := ⟪$s:witnessMap⟫
      $[using $I:term]? $[via $args:term,*]?) => withMainContext do
  let proof ← makeMap s r.isSome I (args.map (·.getElems) |>.getD #[])
  takeMap f h r proof

declare_syntax_cat witnessComposition
syntax localSet:66 " ∘ " localSet:65 : witnessComposition
syntax "(" witnessComposition ")" : witnessComposition

private partial def chain (s : TSyntax `witnessComposition) : TacticM (TSyntax `localSet) := do
  match s with
  | `(witnessComposition| ($x:witnessComposition)) => chain x
  | `(witnessComposition| $g:localSet ∘ $f:localSet) => `(localSet| $g:localSet ∘ $f:localSet)
  | _ => throwUnsupportedSyntax

syntax "obtainₛ " rcasesPat ", " rcasesPat (", " rcasesPat)? " := "
    "⟪" witnessComposition "⟫" (" using " term:max)? (&" via " term,+)? : tactic

syntax (priority := high) "obtainₛ " rcasesPat ", " rcasesPat (", " rcasesPat)? " := "
    "⟪" "invₛ" "(" witnessComposition ")" "⟫" (" using " term:max)? (&" via " term,+)? : tactic
syntax (priority := high) "obtainₛ " ident ", " ident " := "
    "⟪" "ranₛ" "(" witnessComposition ")" "⟫" (" using " term:max)? (&" via " term,+)? : tactic
syntax (priority := high) "obtainₛ " ident ", " ident " := "
    "⟪" "(" witnessComposition ")" " ↾ " term:max "⟫" (" using " term:max)? (&" via " term,+)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $f:rcasesPat, $h:rcasesPat $[, $r:rcasesPat]? :=
      ⟪$s:witnessComposition⟫ $[using $I:term]? $[via $args:term,*]?) => do
  let k := if r.isSome then MapKind.function else MapKind.injection
  let proof ← LetWitness.runComposition (← chain s) k I ((args.map (·.getElems)).getD #[])
  withMainContext <| takeMap f h r proof
| `(tactic| obtainₛ $f:rcasesPat, $h:rcasesPat $[, $r:rcasesPat]? :=
      ⟪invₛ($s:witnessComposition)⟫ $[using $I:term]? $[via $args:term,*]?) => do
  let proof ← LetWitness.runComposition (← chain s) .bijection I ((args.map (·.getElems)).getD #[])
  let g := mkIdent (← mkFreshUserName `comp)
  let hg := mkIdent (← mkFreshUserName `bij)
  withMainContext <| takeStandard g hg proof
  withMainContext do
    let inv ← makeMap (← `(witnessMap| invₛ($g:ident))) r.isSome I #[hg]
    takeMap f h r inv
| `(tactic| obtainₛ $d:ident, $h:ident := ⟪ranₛ($s:witnessComposition)⟫
      $[using $I:term]? $[via $args:term,*]?) => do
  let a ← chain s
  evalTactic (← `(tactic| letₛ $d:ident := ⟪ranₛ($a:localSet)⟫ $[using $I]? $[via $args,*]? with $h:ident))
| `(tactic| obtainₛ $d:ident, $h:ident := ⟪($s:witnessComposition) ↾ $x:term⟫
      $[using $I:term]? $[via $args:term,*]?) => do
  let a ← chain s
  evalTactic (← `(tactic| letₛ $d:ident := ⟪($a:localSet) ↾ ⌜$x:term⌝ₛ⟫ $[using $I]? $[via $args,*]? with $h:ident))

end YesMetaZFC.SetTheory.Witness
