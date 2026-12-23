import YesMetaZFC.Tactic.Slim.Path

open Lean Meta Elab Tactic
namespace YesMetaZFC.Tactic.Slim

/-- `rw` 和 `rewrite` 共有相同的参数树。保留首个关键字与原始区间，区分普通 `rewrite`。 -/
@[scoped macro Lean.Parser.Tactic.rwSeq, no_fallback]
def routeRw : Macro := fun s => do
  unless s[1][0].isNone && s[3].isNone do Macro.throwUnsupported
  return s.setKind ``Lean.Parser.Tactic.rewriteSeq

/-- 沿用 Lean 原生匹配、动机检查、类型类处理和副目标次序，只缩短目标搬运。 -/
private def rwStep (stx : Syntax) (back last : Bool) : TacticM Bool := do
  let r ← Term.withSynthesize <| withMainContext do
    elabRewrite (← getMainGoal) (← getMainTarget) stx back
  let r ← finishElabRewrite r
  if last && r.mvarIds.isEmpty && !r.eNew.hasMVar && !r.eqProof.hasExprMVar then
    if let some p := Proof.last? (← getMainTarget) r.eNew r.eqProof then
      closeMainGoal `rw p
      return true
  let next ← Proof.replace (← getMainGoal) r.eNew r.eqProof
  replaceMainGoal (next :: r.mvarIds)
  return false

@[scoped tactic Lean.Parser.Tactic.rewriteSeq, no_fallback]
def evalRw : Tactic := fun s => do
  unless s[0].getAtomVal == "rw" && s[1][0].isNone && s[3].isNone do throwUnsupportedSyntax
  let rs := s[2][1]
  if !rs.getArgs.isEmpty && rs[0][1].isIdent && rs[0][1].getId.getPrefix.isAnonymous then
    if let some p ← withMainContext <| Path.direct? rs.getSepArgs false then
      closeMainGoal `rw p
      return
  let (_,done) ← foldRWRulesSeq s[0] s[2] ((rs.getNumArgs+1)/2, false) fun (n,_) back term => do
    return (n-1,← rwStep term back (n == 1))
  withTacticInfoContext s[2][2] do
    if !done then
      try withoutRecover <| withReducible <| evalTactic (← `(tactic| rfl))
      catch ex => if ex.isInterrupt || ex.isRuntime then throw ex

end YesMetaZFC.Tactic.Slim
