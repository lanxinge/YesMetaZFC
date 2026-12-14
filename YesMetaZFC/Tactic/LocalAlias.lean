import Lean.Elab.Command
import Lean.Elab.Term
import Lean.ScopedEnvExtension

/-! # 局部记号

`local_alias` 在当前作用域为项指定短名。绑定项遮蔽同名别名，投影沿原项展开。
-/
namespace YesMetaZFC.LocalAlias
open Lean

initialize localAliasExt : ScopedEnvExtension (Name × Syntax) (Name × Syntax) (Std.HashMap Name Syntax) ←
  registerScopedEnvExtension {
    mkInitial := pure {}
    ofOLeanEntry := fun _ e => pure e
    toOLeanEntry := id
    addEntry := fun m (k, v) => m.insert k v
  }

open Elab Command Term Meta

syntax "local_alias " str " => " term : command

elab_rules : command
  | `(local_alias $s:str => $rhs:term) => do
    let key := Name.mkSimple s.getString
    modifyEnv fun env => localAliasExt.addLocalEntry env (key, rhs.raw)

private def splitAliasIdent? (aliases : Std.HashMap Name Syntax) (id : Name) : Option (Syntax × List String) :=
  if aliases.isEmpty then none
  else
    let rec go : Name → Option (Syntax × List String)
      | .str .anonymous s => (aliases.get? (Name.mkSimple s)).map (·, [])
      | .str pre f => (go pre).map fun (b, fs) => (b, fs ++ [f])
      | _ => none
    go id

private def mkProjChain (loc : Syntax) (baseStx : Syntax) (fields : List String) : TermElabM Term := do
  let mut cur : Term := ⟨baseStx⟩
  for f in fields do
    let fid := mkIdentFrom loc (Name.mkSimple f)
    cur ← `(($cur).$fid)
  return cur

private def isBinderShadowed (rootName : Name) : TermElabM Bool := do
  let lctx ← getLCtx
  let some topDecl := lctx.findFromUserName? rootName | return false
  unless (← read).sectionVars.contains rootName do
    return true
  let mut minAuxIdx? : Option Nat := none
  let mut cnt : Nat := 0
  for d in lctx do
    if d.userName == rootName then
      cnt := cnt + 1
    if d.isAuxDecl && !d.userName.isInternal then
      minAuxIdx? := some (match minAuxIdx? with | some m => min m d.index | none => d.index)
  match minAuxIdx? with
  | some auxIdx => return topDecl.index > auxIdx
  | none => return cnt > 1

private partial def expandAliasHead? (stx : Syntax) : TermElabM (Option Syntax) := do
  let aliases := localAliasExt.getState (← getEnv)
  if aliases.isEmpty then return none
  if stx.isIdent then
    let rawId := stx.getId
    let some (baseStx, fields) := splitAliasIdent? aliases rawId | return none
    if ← isBinderShadowed rawId.getRoot then return none
    let expanded ← mkProjChain stx baseStx fields
    return some (← `(($expanded))).raw
  if stx.getKind == ``Lean.Parser.Term.proj then
    let some newTgt ← expandAliasHead? stx[0] | return none
    return some (stx.setArg 0 newTgt)
  return none

def elabLocalAliasIdent : TermElab := fun stx expectedType? => do
  let some expanded ← expandAliasHead? stx | throwUnsupportedSyntax
  elabTerm expanded expectedType?

def elabLocalAliasProj : TermElab := fun stx expectedType? => do
  let some expanded ← expandAliasHead? stx | throwUnsupportedSyntax
  elabTerm expanded expectedType?

def elabLocalAliasApp : TermElab := fun stx expectedType? => do
  let some expandedFn ← expandAliasHead? stx[0] | throwUnsupportedSyntax
  let fnTerm : Term := ⟨expandedFn⟩
  let args : Array Term := stx[1].getArgs.map (⟨·⟩)
  elabTerm (← `($fnTerm $args*)) expectedType?

attribute [term_elab ident] elabLocalAliasIdent
attribute [term_elab Lean.Parser.Term.proj] elabLocalAliasProj
attribute [term_elab Lean.Parser.Term.app] elabLocalAliasApp

end YesMetaZFC.LocalAlias
