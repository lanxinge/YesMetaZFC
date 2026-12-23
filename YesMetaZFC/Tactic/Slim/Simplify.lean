import YesMetaZFC.Tactic.Slim.Path
import YesMetaZFC.Tactic.Slim.Closed
import YesMetaZFC.Tactic.Slim.Slice
import Lean.Meta.Check
import Lean.Elab.Tactic.Simpa

/-! # 原生化简结果的短证明

一般化简仍使用 Lean 的规则库、匹配器、条件消去与未用参数诊断。
只在可识别的证据外壳上消去中转节点。`simpa using` 在同一局部上下文中
化简目标与证据类型，复用两侧的公共子表达式缓存，不引入辅助假设。
-/

open Lean Meta Elab Tactic
namespace YesMetaZFC.Tactic.Slim

private def finish (g : MVarId) (t : Expr) (r : Simp.Result) (fail : Bool) : TacticM Unit := do
  if r.expr.isTrue then
    let some h := r.proof? | do
      g.assign (mkConst ``True.intro)
      replaceMainGoal []
      return
    if let some p := Proof.close? t h then
      g.assign p
      replaceMainGoal []
      return
    g.assign (← mkOfEqTrue h)
    replaceMainGoal []
    return
  if let some h := r.proof? then
    let next ← Proof.replace g r.expr h
    replaceMainGoal [next]
    return
  let next ← if t != r.expr then g.replaceTargetDefEq r.expr else pure g
  if fail && g == next then throwError "`simp` made no progress"
  replaceMainGoal [next]

@[scoped tactic Lean.Parser.Tactic.simp, no_fallback]
def evalShortSimp : Tactic := fun s => withMainContext do
  unless s[5].isNone && s[2].isNone do throwUnsupportedSyntax
  let trace := tactic.simp.trace.get (← getOptions)
  if !trace && !s[3].isNone && s[1][0].isNone && !s[4].isNone then
    if let some p ← Path.direct? s[4][1].getSepArgs true then
      closeMainGoal `simp p
      return
  if !trace && Closed.eligible s then
    if let some h ← Closed.attempt s (← instantiateMVars (← getMainTarget)) then
      closeMainGoal `simp h
      return
  let pack ← mkSimpContext s (eraseLocal := false)
  if pack.ctx.config.suggestions then throwUnsupportedSyntax
  let g ← getMainGoal
  g.checkNotAssigned `simp
  let t ← instantiateMVars (← g.getType)
  let stats ← withLoopChecking pack <| withInstancesTypeCheckNote t do
    let pat ← if !s[3].isNone && s[1][0].isNone && !trace then Chain.eligible? pack else pure none
    let (r, stats) ← Chain.normal pack pack.ctx pat t
    finish g t r pack.ctx.config.failIfUnchanged
    return stats
  if trace then
    traceSimpCall s stats.usedTheorems
  else if Linter.getLinterValue linter.unusedSimpArgs (← Linter.getLinterOptions) then
    withRef s <| warnUnusedSimpArgs pack.simpArgs stats.usedTheorems
  Simp.reportDiag stats.diag

private def cast (before : Expr) (after : Simp.Result) (p : Expr) (forward : Bool) : Expr := Id.run do
  let some eq := after.proof? | return p
  if let some m := Proof.transport? before after.expr eq forward then return m p
  let k := if forward then ``Eq.mp else ``Eq.mpr
  return mkApp4 (mkConst k [Level.zero]) before after.expr eq p

/-- 把 `simpa` 的参数放回 `simp` 的原语法槽。复杂配置不进入此分支。 -/
private def toSimp (s : Syntax) : Syntax :=
  let p := s[3]
  let args := if p[3].isNone then p[3] else p[3][0].setKind nullKind
  mkNode ``Lean.Parser.Tactic.simp #[s[0],p[0],p[1],p[2],args,mkNullNode]

/-- 只有两侧化简后无法直接配合时才引入临时名字，让 Lean 处理隐参和强制转换。
    此处保留已完成的两次化简，失败时也不用重新遍历。 -/
private def align (src dst h sourceTerm : Expr) : TacticM Expr := do
  let n ← mkFreshUserName `h
  withLocalDeclD n src fun x => do
    let v ← Term.elabTerm (mkIdent n) dst
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← inferType v
    unless ← withReducible <| withAssignableSyntheticOpaque <| isDefEq dst ty do
      Term.throwTypeMismatchError dst ty v
        (header? := some m!"Type mismatch: After simplification, term{indentExpr sourceTerm}\n")
    let v ← instantiateMVars v
    if v.hasExprMVar then throwUnsupportedSyntax
    return v.replaceFVar x h

@[scoped tactic Lean.Parser.Tactic.simpa, no_fallback]
def evalShortSimpa : Tactic := fun s => do
  let opts := s[3]
  unless s[1].isNone && s[2].isNone && opts[0][0].isNone && opts[1].isNone &&
      !opts[4].isNone do throwUnsupportedSyntax
  if tactic.simp.trace.get (← getOptions) then throwUnsupportedSyntax
  -- 这两类项通常由期望类型决定证据形状，避免先做一次无效化简。
  let arg := Lean.Parser.Term.dropParens opts[4][1]
  if arg.isOfKind ``Lean.Parser.Term.subst || arg.isOfKind ``Lean.Parser.Term.anonymousCtor then
    throwUnsupportedSyntax
  let g ← getMainGoal
  focus <| g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if tgt.hasExprMVar || tgt.isFalse then throwUnsupportedSyntax
    if !opts[2].isNone then
      if let some h ← Path.transfer? tgt opts[4][1] opts[3] then
        closeMainGoal `simpa h
        return
    let pack ← mkSimpContext (toSimp s) (eraseLocal := false)
    let ctx := pack.ctx.setFailIfUnchanged false
    let pat ← if !opts[2].isNone then Chain.eligible? pack else pure none
    let (fast,seed) ← Slice.attempt opts[4][1] tgt pack ctx pat
    if let some pf := fast then
      closeMainGoal `simpa pf
      Simp.reportDiag seed.diag
      return
    let (dst,cache) ← Chain.normal pack ctx pat tgt seed
    if dst.expr.isTrue then throwUnsupportedSyntax
    let h ← Tactic.elabTerm opts[4][1] none (mayPostpone := true)
    if h.hasExprMVar && !(← occursCheck g h) then throwUnsupportedSyntax
    let src ← instantiateMVars (← inferType h)
    if !(← isProp src) then throwUnsupportedSyntax
    if tgt == src && !h.hasMVar && !dst.expr.isFalse then
      closeMainGoal `simpa h
      Simp.reportDiag cache.diag
      return
    let extra : Simp.State := if src.hasExprMVar then
        {usedTheorems := cache.usedTheorems, diag := cache.diag}
      else {cache with numSteps := 0}
    let (val, cache) ← Chain.normal pack ctx pat src extra
    if val.expr.isFalse then throwUnsupportedSyntax
    let witness := cast src val h true
    -- 先禁止给嵌在 using 实参里的 by 目标赋值，保留该证明自身的求解机会。
    let matched ← if val.expr == dst.expr ||
        (← withReducible <| isDefEq dst.expr val.expr) then
        pure witness
      else align val.expr dst.expr witness h
    if h.hasExprMVar then Term.synthesizeSyntheticMVarsNoPostponing
    let pf ← instantiateMVars (cast tgt dst matched false)
    if pf.hasExprMVar then throwUnsupportedSyntax
    closeMainGoal `simpa pf
    Simp.reportDiag cache.diag

end YesMetaZFC.Tactic.Slim
