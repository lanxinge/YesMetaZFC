import Lean.Elab.Command
import Lean.Elab.Tactic.Simp
import YesMetaZFC.Tactic.Slim.Closed
import YesMetaZFC.SetTheory.Definitional.Language

/-!
# 公式缩写的闭合性合同派生

只为指定公式构造派生普通定理：项、参数向量和公式输入分别提供闭合性前提，
其余参数保持原样。证明只展开该构造一层，再消费已有的子公式合同；生成结果由
Lean 内核检查，不改变对象公式、模板证书或公理。
-/
namespace YesMetaZFC.Automation
open Lean Meta Elab Command Term
open SetTheory Definitional

/-- 模式的开放读法，用于同时展开一元、二元模式和已检查的开放输入。 -/
register_simp_attr schema_eval
register_simp_attr schema_read

def dfc_weaken : (k : Nat) → {d : Nat} → Definitional.Term d → Definitional.Term (d + k)
  | 0, _, t => t
  | k + 1, _, t => (dfc_weaken k t).weaken

theorem dfc_weaken_closed_l (k : Nat) {d : Nat} {t : Definitional.Term d} (h : t.freeSupport = []) :
    (dfc_weaken k t).freeSupport = [] := by
  induction k with
  | zero => exact h
  | succ k ih => balance [Eq.trans, Definitional.Term.freeSupport_weaken, dfc_weaken]

def dfc_tv_weaken : (k : Nat) → {c d : Nat} → Definitional.TermVector c d → Definitional.TermVector c (d + k)
  | 0, _, _, tv => tv
  | k + 1, _, _, tv => (dfc_tv_weaken k tv).weaken

theorem dfc_tv_weaken_closed_l (k : Nat) {c d : Nat} {tv : Definitional.TermVector c d} (h : tv.FreeClosed) :
    (dfc_tv_weaken k tv).FreeClosed := by
  induction k with
  | zero => exact h
  | succ k ih => balance [Iff.mpr, Definitional.TermVector.freeClosed_weaken, dfc_tv_weaken]

theorem dfc_ofFn_closed_l {c d : Nat} {terms : Fin c → Definitional.Term d}
    (h : ∀ i, (terms i).freeSupport = []) : (Definitional.TermVector.ofFn terms).FreeClosed :=
  (Definitional.TermVector.ofFn_freeClosed terms).mpr h

theorem dfc_singleton_closed_l {d : Nat} {t : Definitional.Term d}
    (h : t.freeSupport = []) : (Definitional.TermVector.singleton t).FreeClosed :=
  (Definitional.TermVector.singleton_freeClosed t).mpr h

private def namedFormula (t : Expr) := t.isAppOfArity ``Definitional.Formula 4 &&
  t.getAppArgs[1]!.isConstOf ``Var_scope.named

private def closedPremise? (arg : Expr) : MetaM (Option Expr) := do
  let type ← whnf (← inferType arg)
  if type.isForall && !type.bindingBody!.hasLooseBVars then
    return ← withLocalDeclD `i type.bindingDomain! fun i => do
      let t := mkApp arg i
      unless (← whnf (← inferType t)).isAppOf ``Definitional.Term do return none
      let h ← mkEq (← mkAppM ``Definitional.Term.freeSupport #[t]) (← mkListLit (mkConst ``FreeVarId) [])
      return some (← mkForallFVars #[i] h)
  if type.isAppOf ``Definitional.Term then
    return some (← mkEq (← mkAppM ``Definitional.Term.freeSupport #[arg])
      (← mkListLit (mkConst ``FreeVarId) []))
  if type.isAppOf ``TermVector then
    return some (← mkAppM ``TermVector.FreeClosed #[arg])
  if namedFormula type then
    return some (← mkAppM ``Definitional.Formula.FreeClosed #[arg])
  return none

private partial def peelWeaken (t : Expr) : (Nat × Expr) :=
  let t := t.consumeMData
  if t.isAppOfArity ``Definitional.Term.weaken 2 then
    let (k, base) := peelWeaken t.appArg!
    (k + 1, base)
  else (0, t)

private partial def peelTVWeaken (tv : Expr) : (Nat × Expr) :=
  let tv := tv.consumeMData
  if tv.isAppOfArity ``Definitional.TermVector.weaken 3 then
    let (k, base) := peelTVWeaken tv.appArg!
    (k + 1, base)
  else (0, tv)

private def isProjectWrapper (nm : Name) : Bool :=
  nm == `YesMetaZFC.SetTheory.Definitional.Project.Formula.forallMem ||
  nm == `YesMetaZFC.SetTheory.Definitional.Project.Formula.existsMem ||
  nm == `YesMetaZFC.SetTheory.Definitional.Project.Formula.subset ||
  nm == `YesMetaZFC.SetTheory.Definitional.Project.Formula.extensionalEq ||
  nm == `YesMetaZFC.SetTheory.Definitional.Project.Formula.extensionalNe ||
  nm == `YesMetaZFC.SetTheory.Definitional.Project.Formula.properSubset

private partial def proveTermClosed (hyps : Std.HashMap Expr Expr)
    (cache : IO.Ref (Std.HashMap Expr Expr)) (t : Expr) : MetaM (Option Expr) := do
  let t := t.consumeMData
  if let some h := (← cache.get)[t]? then return some h
  let res ← do
    if let some h := hyps[t]? then pure (some h)
    else
      let (k, base) := peelWeaken t
      if k > 0 then
        let some hBase ← proveTermClosed hyps cache base | return none
        let baseTy ← whnf (← inferType base)
        let d := baseTy.appArg!
        pure (some (mkApp4 (mkConst ``dfc_weaken_closed_l) (mkNatLit k) d base hBase))
      else if t.isAppOfArity ``Definitional.Term.bound 2 then
        pure (some (mkApp2 (mkConst ``Definitional.Term.freeSupport_bound) t.appFn!.appArg! t.appArg!))
      else if t.isAppOfArity ``Definitional.Term.newest 1 then
        pure (some (mkApp (mkConst ``Definitional.Term.freeSupport_newest) t.appArg!))
      else if t.isApp then
        let fn := t.appFn!
        if let some hFn := hyps[fn]? then
          pure (some (mkApp hFn t.appArg!))
        else pure none
      else pure none
  if let some r := res then
    cache.modify (·.insert t r)
  return res

private partial def proveTVClosed (hyps : Std.HashMap Expr Expr)
    (tCache : IO.Ref (Std.HashMap Expr Expr))
    (tvCache : IO.Ref (Std.HashMap Expr Expr)) (tv : Expr) : MetaM (Option Expr) := do
  let tv := tv.consumeMData
  if let some h := (← tvCache.get)[tv]? then return some h
  let res ← do
    if let some h := hyps[tv]? then pure (some h)
    else
      let (k, base) := peelTVWeaken tv
      if k > 0 then
        let some hBase ← proveTVClosed hyps tCache tvCache base | return none
        let bTy ← whnf (← inferType base)
        let c := bTy.appFn!.appArg!
        let d := bTy.appArg!
        pure (some (mkApp5 (mkConst ``dfc_tv_weaken_closed_l) (mkNatLit k) c d base hBase))
      else if tv.isAppOfArity ``Definitional.TermVector.empty 1 then
        pure (some (mkApp (mkConst ``Definitional.TermVector.empty_freeClosed) tv.appArg!))
      else if tv.isAppOfArity ``Definitional.TermVector.singleton 2 then
        let some ht ← proveTermClosed hyps tCache tv.appArg! | return none
        pure (some (mkApp3 (mkConst ``dfc_singleton_closed_l) tv.appFn!.appArg! tv.appArg! ht))
      else if tv.isAppOf `YesMetaZFC.SetTheory.Definitional.Project.Formula.pairArguments then
        let args := tv.getAppArgs
        if args.size == 3 then
          let some hl ← proveTermClosed hyps tCache args[1]! | return none
          let some hr ← proveTermClosed hyps tCache args[2]! | return none
          let pairThm := Lean.mkConst `YesMetaZFC.SetTheory.Definitional.Project.Formula.pairArguments_freeClosed
          pure (some (mkApp5 pairThm args[0]! args[1]! args[2]! hl hr))
        else pure none
      else pure none
  if let some r := res then
    tvCache.modify (·.insert tv r)
  return res

private partial def proveFormulaClosed (env : Environment) (hyps : Std.HashMap Expr Expr)
    (tCache tvCache fCache : IO.Ref (Std.HashMap Expr Expr)) (f : Expr) : MetaM (Option Expr) := do
  let f := f.consumeMData
  if let some h := (← fCache.get)[f]? then return some h
  let res : Option Expr ← do
    if let some h := hyps[f]? then pure (some h)
    else if f.isAppOf ``Definitional.Formula.falsum || f.isAppOf ``Definitional.Formula.truth then
      pure (some (mkConst ``True.intro))
    else if f.isAppOf ``Definitional.Formula.neg ||
            f.isAppOf ``Definitional.Formula.forallE ||
            f.isAppOf ``Definitional.Formula.existsE then
      proveFormulaClosed env hyps tCache tvCache fCache f.appArg!
    else if f.isAppOf ``Definitional.Formula.conj ||
            f.isAppOf ``Definitional.Formula.disj ||
            f.isAppOf ``Definitional.Formula.imp ||
            f.isAppOf ``Definitional.Formula.iff then
      let l := f.appFn!.appArg!
      let r := f.appArg!
      let some hl ← proveFormulaClosed env hyps tCache tvCache fCache l | return none
      let some hr ← proveFormulaClosed env hyps tCache tvCache fCache r | return none
      let pl ← mkAppM ``Definitional.Formula.FreeClosed #[l]
      let pr ← mkAppM ``Definitional.Formula.FreeClosed #[r]
      pure (some (mkApp4 (mkConst ``And.intro) pl pr hl hr))
    else if f.isAppOf ``Definitional.Formula.mem then
      let l := f.appFn!.appArg!
      let r := f.appArg!
      let some hl ← proveTermClosed hyps tCache l | return none
      let some hr ← proveTermClosed hyps tCache r | return none
      pure (some (← mkAppM ``And.intro #[hl, hr]))
    else if f.isAppOf ``Definitional.Formula.atom then
      proveTVClosed hyps tCache tvCache f.appArg!
    else if let .const fn lvls := f.getAppFn then
      let thmNm := fn.appendAfter "_freeClosed"
      if env.contains thmNm then
        let fArgs := f.getAppArgs
        let c := Lean.mkConst thmNm lvls
        let (xs, _, concl) ← forallMetaTelescope (← inferType c)
        if fArgs.size <= xs.size && concl.isAppOf ``Definitional.Formula.FreeClosed then
          let mut ok := true
          for i in [0:fArgs.size] do
            if !(← isDefEq xs[i]! fArgs[i]!) then ok := false
          if ok then
            for i in [fArgs.size:xs.size] do
              let pTy ← instantiateMVars (← inferType xs[i]!)
              if let some (_, lhs, _) := pTy.eq? then
                if lhs.isAppOf ``Definitional.Term.freeSupport then
                  if let some hp ← proveTermClosed hyps tCache lhs.appArg! then
                    xs[i]!.mvarId!.assign hp
                  else ok := false
                else ok := false
              else if pTy.isAppOf ``Definitional.TermVector.FreeClosed then
                if let some hp ← proveTVClosed hyps tCache tvCache pTy.appArg! then
                  xs[i]!.mvarId!.assign hp
                else ok := false
              else if pTy.isAppOf ``Definitional.Formula.FreeClosed then
                if let some hp ← proveFormulaClosed env hyps tCache tvCache fCache pTy.appArg! then
                  xs[i]!.mvarId!.assign hp
                else ok := false
              else ok := false
            if ok then pure (some (← instantiateMVars (mkAppN c xs)))
            else pure none
          else pure none
        else if isProjectWrapper fn then
          if let some uf ← unfoldDefinition? f then
            proveFormulaClosed env hyps tCache tvCache fCache uf
          else pure none
        else pure none
      else if isProjectWrapper fn then
        if let some uf ← unfoldDefinition? f then
          proveFormulaClosed env hyps tCache tvCache fCache uf
        else pure none
      else pure none
    else pure none
  if let some r := res then
    fCache.modify (·.insert f r)
  return res

/-- 用局部证据和已有的闭合性引理核对公式中的项、列和子公式，
    避免展开谓词的数学正文。 -/
private def closeLocalFormula (f : Expr) : MetaM (Option Expr) := do
  let mut hyps : Std.HashMap Expr Expr := {}
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let p := h.type.consumeMData
    if p.isAppOf ``Definitional.Formula.FreeClosed || p.isAppOf ``TermVector.FreeClosed then
      hyps := hyps.insert p.appArg! h.toExpr
    else if let some (_, lhs, rhs) := p.eq? then
      if lhs.isAppOf ``Definitional.Term.freeSupport && rhs.isAppOf ``List.nil then
        hyps := hyps.insert lhs.appArg! h.toExpr
  proveFormulaClosed (← getEnv) hyps (← IO.mkRef {}) (← IO.mkRef {}) (← IO.mkRef {}) f

/-- 直接证明 `φ.FreeClosed`。可用 `closedₛ [φ, h]` 指定额外的展开式和闭合性引理。 -/
syntax (name := proveClosed) "closedₛ" (" [" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| closedₛ $[[$xs:term,*]]?) => Tactic.withMainContext do
    let g ← Tactic.getMainGoal
    let p := (← instantiateMVars (← g.getType)).consumeMData
    unless p.isAppOf ``Definitional.Formula.FreeClosed do
      throwError "closedₛ 需要公式的 FreeClosed 目标"
    if xs.isNone then
      let mut f := p.appArg!.consumeMData
      while f.isFVar do
        let some v := (← f.fvarId!.getDecl).value? | break
        f := v.consumeMData
      let saved ← Tactic.saveState
      let ok ← try
        -- 优先按已登记的闭合性引理组合。显式局部证据和特殊参数列仍走原有的解构。
        let some h ← (YesMetaZFC.Tactic.Slim.Closed.prove? p f false <||> closeLocalFormula f)
          | pure false
        let h ← instantiateMVars h
        pure (!h.hasExprMVar && !h.hasSorry && (← g.checkedAssign h))
      catch e =>
        if e.isRuntime || e.isInterrupt then throw e
        pure false
      if ok then return ← Tactic.replaceMainGoal []
      saved.restore
      if f != p.appArg! then Tactic.replaceMainGoal [← g.change (mkApp p.appFn! f)]
    let hs := xs.map (·.getElems) |>.getD #[]
    Tactic.evalTactic (← `(tactic|
      focus (simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, $[$hs:term],*]; done)))

private def tryProveFreeClosedDirect (source : Name) (type : Expr) : TermElabM (Option Expr) := do
  let env ← getEnv
  let some (.defnInfo defn) := env.find? source | return none
  try
    forallTelescope type fun xs target => do
      let mut hyps : Std.HashMap Expr Expr := {}
      let mut termArgs : Array Expr := #[]
      for x in xs do
        let tx ← inferType x
        if let some (_, lhs, _) := tx.eq? then
          if lhs.isAppOf ``Definitional.Term.freeSupport then
            hyps := hyps.insert lhs.appArg! x
        else if tx.isAppOf ``Definitional.Formula.FreeClosed || tx.isAppOf ``TermVector.FreeClosed then
          hyps := hyps.insert tx.appArg! x
        else if tx.isForall && !tx.bindingBody!.hasLooseBVars then
          if let some (_, lhs, _) := tx.bindingBody!.eq? then
            if lhs.isAppOf ``Definitional.Term.freeSupport && lhs.appArg!.isApp && lhs.appArg!.appArg! == .bvar 0 then
              hyps := hyps.insert lhs.appArg!.appFn! x
            else
              termArgs := termArgs.push x
          else
            termArgs := termArgs.push x
        else
          termArgs := termArgs.push x
      let body := defn.value.beta termArgs
      let tCache ← IO.mkRef {}
      let tvCache ← IO.mkRef {}
      let fCache ← IO.mkRef {}
      let some prf ← (proveFormulaClosed env hyps tCache tvCache fCache body <||>
          YesMetaZFC.Tactic.Slim.Closed.prove? target body true) | return none
      let fullPrf ← mkLambdaFVars xs prf
      synthesizeSyntheticMVarsNoPostponing
      let fullPrf ← instantiateMVars fullPrf
      if fullPrf.hasSorry || fullPrf.hasMVar || !(← isDefEq (← inferType fullPrf) type) then
        return none
      check fullPrf
      return some fullPrf
  catch _ =>
    return none

/-- 为公式构造 `f` 生成并注册 `f_freeClosed`；不支持的构造必须显式给出合同。 -/
syntax (name := deriveFreeClosed) "derive_free_closed " ident : command

elab_rules : command
  | `(derive_free_closed $id:ident) => do
      let source ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let theoremName := source.appendAfter "_freeClosed"
      liftTermElabM do
        let info ← getConstInfo source
        let type ← forallTelescope info.type fun args result => do
          unless namedFormula (← whnf result) do
            throwError "derive_free_closed 要求返回 Definitional.Formula 的构造"
          let conclusion ← mkAppM ``Definitional.Formula.FreeClosed
            #[mkAppN (mkConst source (info.levelParams.map Level.param)) args]
          let mut type := conclusion
          for arg in args.reverse do
            if let some premise ← closedPremise? arg then
              type ← mkArrow premise type
          mkForallFVars args type
        let proof ← match ← tryProveFreeClosedDirect source type with
          | some p => pure p
          | none =>
            let p ← elabTermEnsuringType (← `(by
              intros
              simp -implicitDefEqProofs [$id:term, Definitional.Formula.FreeClosed, *])) type
            synthesizeSyntheticMVarsNoPostponing
            instantiateMVars p
        if proof.hasSorry || proof.hasMVar then
          throwError "闭合性合同未完成内核证明"
        addDecl (.thmDecl {
          name := theoremName
          levelParams := info.levelParams
          type := type
          value := proof })
      elabCommand (← `(attribute [simp] $(mkIdent theoremName)))

end YesMetaZFC.Automation
