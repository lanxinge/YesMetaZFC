import YesMetaZFC.Tactic.DSL.SetTheory.PredicateSound
import YesMetaZFC.Tactic.DSL.SetTheory.Surface
import Lean.Elab.Command

/-! # 一份纸面定义的语法、语义与满足性定理

`set_predicate_rule p := lemma` 用现成的满足性定理登记一个关系。
`set_predicate P_d / p_m (x y) in M := ⟪∀ z ∈ x, z ∈ y⟫`
同时定义模型谓词、对象公式、`p_sat_l` 和 `p_m_freeClosed`。
有编码约定时可写 `in M using I`；证明也可直接取已有前提的投影，如 `using hKP, hKP.1`。
例如登记 `set_predicate_rule equip := Formula.satisfies_equinumerous_iff` 后，
`equip(x, y)` 的公式取编码约定，语义取其解释，满足性定理再取外延性。
规则的集合实参按定理绑定顺序排列。形如 `op[3] (c, i, j)` 的方括号依次给出
当前调用所需的额外数据参数。复合谓词以其语义名登记，可供后续声明调用。
也可直接以满足性定理作叶子。第二种编码用 `existing P` 复用定义相等的模型谓词，
以 `satisfies name` 指定读法定理名。`(a b) bound` 将二者依次解释为固定深度的坐标 0、1。

默认阶段为 1；`in M at_stage 0` 使用同一语言解释下的零阶公式。
形参 `v:k` 是有限行，`v:index[G]` 由类型 G 索引，`v[i]` 取坐标，`v[0:k]` 取连续子行；`rowₛ[…]`、
`consₛ(x,v)` 与 `selectₛ(v,f)` 分别组行、添加首项和重排，`constₛ(n,x)` 是长为 n 的常值行。记录语言中的
`∃ v : k, …` 与 `∀ v : k, …` 使用已有的块量词。有限合取 `⋀ᶠ i : k, …`
遍历 Fin k，析取 `⋁ˡ i ∈ L, …` 遍历给定的 List。
`e:assign[k]` 和 `e:env[k]` 的模型参数均是完整赋值，语法参数分别取函数行及 TermVector。
-/
namespace YesMetaZFC.SetTheory.Surface
open Lean Meta Elab Command
open Definitional.Project

syntax:max ident "(" setTerm,* ")" : setFormula
syntax:max ident "[" term,+ "]" "(" setTerm,* ")" : setFormula
declare_syntax_cat spParam
syntax ident (":" term:max)? : spParam
syntax ident ":env[" term "]" : spParam
syntax ident ":assign[" term "]" : spParam
syntax ident ":index[" term "]" : spParam
syntax:max ident "[" num "]" : setTerm
syntax:max ident "[" ident "]" : setTerm
syntax:max ident "[" "⌜" term "⌝ₛ" "]" : setTerm
syntax:max ident "[" num ":" term:max "]" : setTerm
syntax:max "∀ " ident " : " term ", " setFormula:10 : setFormula
syntax:max "∃ " ident " : " term ", " setFormula:10 : setFormula
syntax:max "⋀ᶠ " ident " : " term ", " setFormula:10 : setFormula
syntax:max "⋁ˡ " ident " ∈ " term ", " setFormula:10 : setFormula
syntax:max "rowₛ[" setTerm,* "]" : setTerm
syntax:max "consₛ(" setTerm "," setTerm ")" : setTerm
syntax:max "constₛ(" term "," setTerm ")" : setTerm
syntax:max "selectₛ(" setTerm "," term ")" : setTerm
syntax:max "if " term " then " setTerm " else " setTerm : setTerm
syntax:max "if " term " then " setFormula " else " setFormula : setFormula
syntax "set_predicate_rule " ident " := " ident : command
syntax (docComment)? ("private ")? "set_predicate " (&"existing")? ident ("[" ident,+ "]")?
  " / " ident ("[" ident,+ "]")? " (" spParam* ")" (&"bound")? " in " ident (&"at_stage" term:max)?
  (" using " term:max,+)? (&"satisfies" ident)? " := " "⟪" setFormula "⟫" : command

private def ruleKey (n : Name) := n.appendAfter "_sp_rule"

private def sides (ty : Expr) : MetaM (Expr × Expr × Expr) := do
  let some (lhs, rhs) := ty.iff? | throwError "规则须为满足关系与模型命题的等价"
  if lhs.isAppOfArity ``Formula.satisfies 4 then
    return (lhs.appFn!.appArg!, lhs.appArg!, rhs)
  if lhs.isAppOf ``Definitional.Semantics.satisfies then
    let interp := lhs.getAppArgs[1]!
    unless ← isDefEq interp (← mkConstWithFreshMVarLevels ``Semantics.interpretation) do
      throwError "规则须使用 Project 的语言解释"
    return (lhs.appFn!.appArg!, lhs.appArg!, rhs)
  throwError "规则左端应为 Project 解释下的满足关系"

private def registerRule (aliasName thm : Name) : CommandElabM Unit := do
  let key := ruleKey aliasName
  let env ← getEnv
  let aliases := getAliases env key false
  if aliases == [thm] then return
  if env.contains key || !aliases.isEmpty then throwError "谓词规则名 {aliasName} 已占用"
  modifyEnv fun env => Lean.addAlias env key thm

private def termParams (xs : Array Expr) : MetaM (Array Expr) :=
  xs.filterM fun x => do
    let t ← whnf (← inferType x)
    if t.isForall && !t.bindingBody!.hasLooseBVars then
      return (← whnf t.bindingBody!).isAppOf ``Definitional.Term
    return t.isAppOf ``Definitional.Term || t.isAppOf ``Definitional.TermVector

private def evalSlot? (env : Expr) (terms : Array Expr) (e : Expr) : Option (Nat × Option Expr) := do
  if e.isAppOf ``Definitional.TermVector.evalEnv && e.appArg! == env then
    return (← terms.idxOf? e.appFn!.appArg!, none)
  guard (e.isAppOfArity ``Definitional.Term.eval 4 && e.appFn!.appArg! == env)
  let t := e.appArg!
  if let some i := terms.idxOf? t then return (i, none)
  guard t.isApp
  let j := t.appArg!
  if let some i := terms.idxOf? t.appFn! then return (i, some j)
  -- 固定深度的整行会把函数应用归约为直接访问绑定坐标。
  guard (t.isAppOf ``Definitional.Term.bound)
  let i ← terms.findIdx? fun v =>
    v.isLambda && v.bindingBody!.isAppOf ``Definitional.Term.bound && v.bindingBody!.appArg! == .bvar 0
  return (i, some j)

private def readValues (env : Expr) (ts vs : Array Expr) (p : Expr) : Expr :=
  p.replace fun e => do
    let (i, idx) ← evalSlot? env ts e
    let v ← vs[i]?
    return idx.elim v (mkApp v)

private def checkRule (name : Name) : TermElabM Unit := do
    forallTelescope (← getConstInfo name).type fun xs ty => do
      let (env, _, p) ← sides ty
      unless xs.contains env do throwError "规则的赋值须为独立参数"
      let ts ← termParams xs
      let raw := p.findExt? fun e =>
        if (evalSlot? env ts e).isSome then .done
        else if e.isAppOf ``Env.free && e.appArg! == env then .done
        else if e == env || ts.contains e then .found else .visit
      if raw.isSome then
        throwError "规则的语义端只能通过当前赋值下各形式项的取值引用语法参数"

elab_rules : command
  | `(set_predicate_rule $id := $thm) => do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thm
    liftTermElabM (checkRule name)
    registerRule ((← getCurrNamespace) ++ id.getId) name

/-- 一项在当前赋值中的取值；穿过量词时按需惰性复合，避免未用变量冗余弱化。 -/
private structure Entry where
  term : Expr
  eqn : Expr
  deriving Inhabited

private structure ReadOut where
  formula : Expr
  prop : Expr
  proof : Expr
  deriving Inhabited

private structure Scope where
  model : Expr
  stage : Expr
  env : Expr
  inputs : Array Expr
  vars : List (Name × Entry)
  parent : Option (Expr × Expr × Scope)
  cache : IO.Ref (Std.HashMap Name Entry)
  premises : IO.Ref (Array Expr)
  outer : LocalContext
  insts : LocalInstances

private def weakenEntry (oldEnv x : Expr) (a : Entry) : TermElabM Entry := do
  let t ← whnf (← inferType a.term)
  if t.isAppOf ``Definitional.TermVector then
    let term' ← mkAppM ``Definitional.TermVector.weaken #[a.term]
    let eqn' ← if a.eqn.isAppOf ``Eq.refl then
        mkAppM ``Definitional.TermVector.evalEnv_weaken #[a.term, oldEnv, x]
      else
        mkAppM ``sp_evalEnv_weaken_eq #[x, a.eqn]
    return ⟨term', eqn'⟩
  if t.isForall then
    return ← withLocalDeclD `i t.bindingDomain! fun i => do
      let v := (mkApp a.term i).headBeta
      let bodyEqn := (mkApp a.eqn i).headBeta
      let v' ← mkLambdaFVars #[i] (← mkAppM ``Definitional.Term.weaken #[v])
      let h ← if bodyEqn.isAppOf ``Eq.refl then
          mkAppM ``Definitional.Term.eval_weaken #[oldEnv, x, v]
        else
          mkAppM ``sp_eval_weaken_eq #[x, bodyEqn]
      return ⟨v', ← mkLambdaFVars #[i] h⟩
  let term' ← mkAppM ``Definitional.Term.weaken #[a.term]
  let eqn' ← if a.eqn.isAppOf ``Eq.refl then
      mkAppM ``Definitional.Term.eval_weaken #[oldEnv, x, a.term]
    else
      mkAppM ``sp_eval_weaken_eq #[x, a.eqn]
  return ⟨term', eqn'⟩

private partial def lookupVar? (s : Scope) (nm : Name) : TermElabM (Option Entry) := do
  if let some (_, v) := s.vars.find? (·.1 == nm) then return some v
  if let some v := (← s.cache.get)[nm]? then return some v
  let some (oldEnv, x, parent) := s.parent | return none
  let some a ← lookupVar? parent nm | return none
  let a' ← weakenEntry oldEnv x a
  s.cache.modify (·.insert nm a')
  return some a'

private def lookupVar (s : Scope) (id : Ident) : TermElabM Entry := do
  let some v ← lookupVar? s id.getId | throwErrorAt id "未绑定的集合变量 {id}"
  return v

private partial def collectVarNames (s : Scope) : List Name :=
  let own := s.vars.map Prod.fst
  match s.parent with
  | none => own
  | some (_, _, p) => own ++ collectVarNames p

private partial def readTerm (s : Scope) (stx : Syntax) : TermElabM Entry := do
  let cons (a b : Entry) := do
    return (⟨← mkAppM ``sp_cons #[a.term, b.term], ← mkAppM ``sp_cons_eval_l #[a.eqn, b.eqn]⟩ : Entry)
  match stx with
  | `(setTerm| selectₛ($r:setTerm, $f:term)) => do
    let r ← readTerm s r
    let f ← Term.elabTerm f none
    let t ← whnf (← inferType f)
    unless t.isForall do throwError "重排索引应为函数"
    withLocalDeclD `i t.bindingDomain! fun i => do
      let j := (mkApp f i).headBeta
      return ⟨← mkLambdaFVars #[i] ((mkApp r.term j).headBeta),
        ← mkLambdaFVars #[i] ((mkApp r.eqn j).headBeta)⟩
  | `(setTerm| consₛ($a:setTerm, $b:setTerm)) => cons (← readTerm s a) (← readTerm s b)
  | `(setTerm| constₛ($n:term, $a:setTerm)) => do
    let n ← Term.elabTermEnsuringType n (mkConst ``Nat)
    let a ← readTerm s a
    withLocalDeclD `i (mkApp (mkConst ``Fin) n) fun i => do
      return ⟨← mkLambdaFVars #[i] a.term, ← mkLambdaFVars #[i] a.eqn⟩
  | `(setTerm| rowₛ[$args:setTerm,*]) => do
    let d := (← inferType s.env).appArg!
    let nil : Entry := ⟨← mkAppM ``sp_nil_m #[d], ← mkAppM ``sp_nil_eval_l #[s.env]⟩
    args.getElems.foldrM (fun a b => do cons (← readTerm s a) b) nil
  | `(setTerm| if $b:term then $l:setTerm else $r:setTerm) => do
    let b ← Term.elabTermEnsuringType b (mkConst ``Bool)
    let h ← mkAppM ``sp_if_eval_l #[b, (← readTerm s l).eqn, (← readTerm s r).eqn]
    let some (_, lhs, _) := (← inferType h).eq? | throwError "需要布尔分支取值等式"
    return ⟨lhs.appArg!, h⟩
  | `(setTerm| $id:ident) => lookupVar s id
  | `(setTerm| $id:ident[$i:num]) => do
    let v ← lookupVar s id
    let t ← whnf (← inferType v.term)
    unless t.isForall do throwErrorAt id "需要有限元组"
    let idx ← if (← whnf t.bindingDomain!).isAppOf ``Fin then `(⟨$i, by decide⟩) else pure ⟨i.raw⟩
    let j ← Term.elabTermEnsuringType idx t.bindingDomain!
    -- 先完成下标的界证明，再比较规则中的用项。
    Term.synthesizeSyntheticMVarsNoPostponing
    let j ← instantiateMVars j
    return ⟨(mkApp v.term j).headBeta, (mkApp v.eqn j).headBeta⟩
  | `(setTerm| $id:ident[$i:ident]) => do
    let v ← lookupVar s id
    let t ← whnf (← inferType v.term)
    unless t.isForall do throwErrorAt id "需要有限元组"
    let j ← Term.elabTermEnsuringType i t.bindingDomain!
    return ⟨(mkApp v.term j).headBeta, (mkApp v.eqn j).headBeta⟩
  | `(setTerm| $id:ident[⌜$i:term⌝ₛ]) => do
    let v ← lookupVar s id
    let t ← whnf (← inferType v.term)
    unless t.isForall do throwErrorAt id "需要有限元组"
    let j ← Term.elabTermEnsuringType i t.bindingDomain!
    return ⟨(mkApp v.term j).headBeta, (mkApp v.eqn j).headBeta⟩
  | `(setTerm| $id:ident[$b:num : $n:term]) => do
    let v ← lookupVar s id
    let t ← whnf (← inferType v.term)
    unless t.isForall && t.bindingDomain!.isAppOf ``Fin do throwErrorAt id "切片要求有限元组"
    let b := mkNatLit b.getNat
    let n ← Term.elabTermEnsuringType n (mkConst ``Nat)
    let h ← Term.elabTermEnsuringType (← `(by omega))
      (← mkAppM ``Nat.le #[← mkAppM ``Nat.add #[b,n], t.bindingDomain!.appArg!])
    withLocalDeclD `i (mkApp (mkConst ``Fin) n) fun i => do
      let j ← mkAppM ``sp_slice_index #[b,n,h,i]
      return ⟨← mkLambdaFVars #[i] ((mkApp v.term j).headBeta),
        ← mkLambdaFVars #[i] ((mkApp v.eqn j).headBeta)⟩
  | `(setTerm| ($t:setTerm)) => readTerm s t
  | _ => throwErrorAt stx "谓词声明中的项应为参数或量词变量"

private partial def isReflEqn : Expr → Bool
  | e => e.isAppOf ``Eq.refl || match e with | .lam _ _ b _ => isReflEqn b | _ => false

/-- 由定理的左右两端读取公式和语义。只对实际经过弱化的实参生成同余改写，其余保持原式。 -/
private def readRule (s : Scope) (name : Name) (args : Array Entry)
    (byReduction := false) (params : Array Term := #[]) : TermElabM ReadOut := do
  let c ← mkConstWithFreshMVarLevels name
  let (xs, _, ty) ← forallMetaTelescope (← inferType c)
  let (env, φ, rhs) ← sides ty
  unless env.isMVar && (← isDefEq (← inferType env) (← inferType s.env)) do
    throwError "规则 {name} 的赋值与当前模型不匹配"
  env.mvarId!.assign s.env
  let formulaType ← mkAppM ``Formula #[s.stage, (← inferType s.env).appArg!]
  unless ← isDefEq (← inferType φ) formulaType do
    throwError "规则 {name} 的公式阶段与当前声明不匹配"
  let ts ← termParams xs
  unless ts.size == args.size do throwError "谓词 {name} 需要 {ts.size} 个集合项，实际给了 {args.size} 个"
  -- 元组实参已决定其长度，先统一类型，再处理调用点的附加参数。
  for t in ts, a in args do
    unless ← isDefEq (← inferType t) (← inferType a.term) do
      throwError "规则 {name} 的对象参数类型不符"
  for x in xs do
    if !(← x.mvarId!.isAssigned) && !ts.contains x then
      let tx ← inferType x
      let candidates ← s.inputs.filterM fun a => withoutModifyingState <| do isDefEq tx (← inferType a)
      if candidates.size > 1 then throwError "规则 {name} 的参数 {tx} 对应多个 using 实参"
      if let some a := candidates[0]? then
        discard <| isDefEq tx (← inferType a)
        x.mvarId!.assign a
  -- 解释参数先决定编码约定，再按绑定次序检查调用点的参数（如操作码）。
  let mut i := 0
  for x in xs do
    if !(← x.mvarId!.isAssigned) && !ts.contains x then
      let t ← instantiateMVars (← inferType x)
      unless ← isProp t do
        let some stx := params[i]? | throwError "规则 {name} 缺少类型为 {t} 的参数"
        x.mvarId!.assign (← Term.elabTermEnsuringType stx.raw t)
        i := i + 1
  unless i == params.size do throwError "规则 {name} 只需要 {i} 个额外数据参数"
  for x in xs do
    if !(← x.mvarId!.isAssigned) && !ts.contains x then
      let t ← instantiateMVars (← inferType x)
      let hs ← s.premises.get
      if let some h ← hs.findM? fun h => do isDefEq (← inferType h) t then
        x.mvarId!.assign h
      else
        if t.hasMVar || (t.find? fun e => e.isFVar && !s.outer.contains e.fvarId!).isSome then
          throwError "规则 {name} 的前提依赖局部对象：{t}"
        let h ← mkFreshExprMVarAt s.outer s.insts t .natural (← x.mvarId!.getDecl).userName
        x.mvarId!.assign h
        s.premises.set (hs.push h)
  let dom ← mkAppM ``Structure.Domain #[s.model]
  let rhs ← instantiateMVars rhs
  let mut changedTs : Array Expr := #[]
  let mut changedTypes : Array (Name × Expr) := #[]
  let mut changedEqns : Array Expr := #[]
  let mut changedVals : Array Expr := #[]
  for x in ts, a in args do
    if !isReflEqn a.eqn then
      changedTs := changedTs.push x
      let xt ← whnf (← inferType x)
      if xt.isAppOf ``Definitional.TermVector then
        changedTypes := changedTypes.push (`η, ← mkAppM ``Env #[s.model, xt.appFn!.appArg!])
      else
        changedTypes := changedTypes.push (`v, ← if xt.isForall then mkArrow xt.bindingDomain! dom else pure dom)
      let eTy ← inferType a.eqn
      let (eqProof, rhsVal) ← if eTy.isForall then
          let rhsBody := eTy.bindingBody!.appArg!
          pure (← mkAppM ``funext #[a.eqn], Expr.lam eTy.bindingName! eTy.bindingDomain! rhsBody eTy.bindingInfo!)
        else
          pure (a.eqn, eTy.appArg!)
      changedEqns := changedEqns.push eqProof
      changedVals := changedVals.push rhsVal
  for t in ts, a in args do t.mvarId!.assign a.term
  let φ ← instantiateMVars φ
  let ty ← instantiateMVars ty
  let h ← if byReduction then do
      -- 核心原子的等价两端定义相等，直接使用 Iff.rfl。
      let some (lhs, _) := ty.iff? | throwError "需要等价式"
      mkExpectedTypeHint (← mkAppOptM ``Iff.rfl #[some lhs]) ty
    else instantiateMVars (mkAppN c xs)
  if changedEqns.isEmpty then
    let (_, _, concreteProp) ← sides (← instantiateMVars ty)
    return { formula := φ, prop := concreteProp, proof := h }
  let fChanged ← withLocalDeclsDND changedTypes fun vs =>
    mkLambdaFVars vs (readValues s.env changedTs vs rhs)
  let mut eqn ← mkEqRefl fChanged
  for eqProof in changedEqns do
    eqn ← mkCongr eqn eqProof
  let prop := (fChanged.beta changedVals).headBeta
  let proof ← mkAppM ``Iff.trans #[h, ← mkIffOfEq eqn]
  return { formula := φ, prop, proof }

private def extend (s : Scope) (id : Name) (x : Expr) : TermElabM Scope := do
  let h ← mkAppM ``Definitional.Term.eval_newest #[s.env, x]
  let some (_, v, _) := (← inferType h).eq? | throwError "栈顶取值定理类型错误"
  let env' ← mkAppM ``Env.push #[s.env, x]
  let cache ← IO.mkRef {}
  return { s with env := env', vars := [(id, ⟨v.appArg!, h⟩)], parent := some (s.env, x, s), cache }

private def readApp (s : Scope) (id : Ident) (params : Array Term)
    (args : Array (TSyntax `setTerm)) : TermElabM ReadOut := do
  let key := mkIdentFrom id (ruleKey id.getId)
  let n ← try realizeGlobalConstNoOverloadWithInfo key catch _ => do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    if let [rule] := getAliases (← getEnv) (ruleKey name) false then pure rule
    else
      checkRule name
      pure name
  readRule s n (← args.mapM fun t => readTerm s t) false params

mutual
private partial def readBody (s : Scope) (stx : Syntax) : TermElabM ReadOut := withRef stx do
  let atom (n : Name) (ts : Array Syntax) := do readRule s n (← ts.mapM (readTerm s)) true
  let stageOne := s.stage == mkNatLit 1
  let bin (fName : Name) (pFn : Expr → Expr → TermElabM Expr) (cName : Name) (l r : Syntax) : TermElabM ReadOut := do
    let rl ← readBody s l
    let rr ← readBody s r
    return {
      formula := ← mkAppM fName #[rl.formula, rr.formula]
      prop := ← pFn rl.prop rr.prop
      proof := ← mkAppOptM cName #[some s.model, some s.stage, none, some s.env,
        some rl.formula, some rr.formula, some rl.prop, some rr.prop, some rl.proof, some rr.proof] }
  match ← liftMacroM (expandMacros stx) with
  | `(setFormula| if $b:term then $l:setFormula else $r:setFormula) => do
    let b ← Term.elabTermEnsuringType b (mkConst ``Bool)
    let rl ← readBody s l
    let rr ← readBody s r
    return {
      formula := ← mkAppM ``ite #[← mkAppM ``Eq #[b, mkConst ``Bool.true], rl.formula, rr.formula]
      prop := ← mkAppM ``ite #[← mkAppM ``Eq #[b, mkConst ``Bool.true], rl.prop, rr.prop]
      proof := ← mkAppOptM ``sp_if_sat_l #[some s.model, some s.stage, none, some s.env, some b,
        some rl.formula, some rr.formula, some rl.prop, some rr.prop, some rl.proof, some rr.proof] }
  | `(setFormula| ($p:setFormula)) => readBody s p
  | `(setFormula| ⊥) => atom ``sp_falsum_sat_l #[]
  | `(setFormula| ⊤) => atom ``sp_truth_sat_l #[]
  | `(setFormula| $a:setTerm ∈ $b:setTerm) => atom ``sp_mem_sat_l #[a,b]
  | `(setFormula| $a:setTerm ⊆ $b:setTerm) =>
    if stageOne then atom ``Formula.satisfies_subset_iff #[a,b] else
      let z := mkIdent (← mkFreshUserName `z)
      readBody s (← `(setFormula| ∀ $z:ident, $z:ident ∈ $a:setTerm → $z:ident ∈ $b:setTerm))
  | `(setFormula| $a:setTerm = $b:setTerm) =>
    if stageOne then atom ``Formula.satisfies_extensionalEq_iff #[a,b] else
      let z := mkIdent (← mkFreshUserName `z)
      readBody s (← `(setFormula| ∀ $z:ident, $z:ident ∈ $a:setTerm ↔ $z:ident ∈ $b:setTerm))
  | `(setFormula| $a:setTerm <ₒ $b:setTerm) => atom ``sp_mem_sat_l #[a,b]
  | `(setFormula| $a:setTerm ≤ₒ $b:setTerm) => readBody s (← `(setFormula| $a:setTerm ⊆ $b:setTerm))
  | `(setFormula| $a:setTerm ∈ 𝒫($b:setTerm)) => readBody s (← `(setFormula| $a:setTerm ⊆ $b:setTerm))
  | `(setFormula| $a:setTerm ∈ ($b:setTerm ∩ $c:setTerm)) =>
    readBody s (← `(setFormula| ($a:setTerm ∈ $b:setTerm) ∧ ($a:setTerm ∈ $c:setTerm)))
  | `(setFormula| $a:setTerm ∈ ($b:setTerm ∖ $c:setTerm)) =>
    readBody s (← `(setFormula| ($a:setTerm ∈ $b:setTerm) ∧ ($a:setTerm ∉ $c:setTerm)))
  | `(setFormula| $a:setTerm ∈ ⋃ $b:setTerm) =>
    let z := mkIdent (← mkFreshUserName `z)
    readBody s (← `(setFormula| ∃ $z:ident ∈ $b:setTerm, $a:setTerm ∈ $z:ident))
  | `(setFormula| $a:setTerm ∉ $b:setTerm) => readBody s (← `(setFormula| ¬ ($a:setTerm ∈ $b:setTerm)))
  | `(setFormula| $a:setTerm ≠ $b:setTerm) => readBody s (← `(setFormula| ¬ ($a:setTerm = $b:setTerm)))
  | `(setFormula| $a:setTerm ⊊ $b:setTerm) => readBody s (← `(setFormula| ($a:setTerm ⊆ $b:setTerm) ∧ ($a:setTerm ≠ $b:setTerm)))
  | `(setFormula| $id:ident($ts:setTerm,*)) => readApp s id #[] ts.getElems
  | `(setFormula| $id:ident[$ps:term,*]($ts:setTerm,*)) => readApp s id ps.getElems ts.getElems
  | `(setFormula| ¬ $p:setFormula) => do
    let r ← readBody s p
    return {
      formula := ← mkAppM ``Definitional.Formula.neg #[r.formula]
      prop := ← mkAppM ``Not #[r.prop]
      proof := ← mkAppOptM ``sp_neg_sat_l #[some s.model, some s.stage, none, some s.env,
        some r.formula, some r.prop, some r.proof] }
  | `(setFormula| $l:setFormula ∧ $r:setFormula) => bin ``Definitional.Formula.conj (fun a b => mkAppM ``And #[a, b]) ``sp_conj_sat_l l r
  | `(setFormula| $l:setFormula ∨ $r:setFormula) => bin ``Definitional.Formula.disj (fun a b => mkAppM ``Or #[a, b]) ``sp_disj_sat_l l r
  | `(setFormula| $l:setFormula → $r:setFormula) => bin ``Definitional.Formula.imp (fun a b => mkArrow a b) ``sp_imp_sat_l l r
  | `(setFormula| $l:setFormula ↔ $r:setFormula) => bin ``Definitional.Formula.iff (fun a b => mkAppM ``Iff #[a, b]) ``sp_iff_sat_l l r
  | `(setFormula| ∀ $xs:ident* , $p:setFormula) => readBinders s true xs.toList p
  | `(setFormula| ∃ $xs:ident* , $p:setFormula) => readBinders s false xs.toList p
  | `(setFormula| ∀ $x:ident ∈ $a:setTerm, $p:setFormula) => readBound s true x a p
  | `(setFormula| ∃ $x:ident ∈ $a:setTerm, $p:setFormula) => readBound s false x a p
  | `(setFormula| ∀ $x:ident : $n:term, $p:setFormula) =>
    readRow s true x (← Term.elabTermEnsuringType n (mkConst ``Nat)) p
  | `(setFormula| ∃ $x:ident : $n:term, $p:setFormula) =>
    readRow s false x (← Term.elabTermEnsuringType n (mkConst ``Nat)) p
  | `(setFormula| ⋀ᶠ $i:ident : $n:term, $p:setFormula) => do
    unless stageOne do throwError "记录语言的有限合取仅用于阶段 1"
    let n ← Term.elabTermEnsuringType n (mkConst ``Nat)
    withLocalDeclD i.getId (mkApp (mkConst ``Fin) n) fun j => do
      let r ← readBody s p
      let body ← mkLambdaFVars #[j] r.formula
      let h ← mkAppM `YesMetaZFC.SetTheory.Internal.rb_conj_sat_l #[s.env, body]
      let eqn ← mkAppM ``forall_congr' #[← mkLambdaFVars #[j] r.proof]
      let proof ← mkAppM ``Iff.trans #[h, eqn]
      let prop ← mkForallFVars #[j] r.prop
      return { formula := ← mkAppM `YesMetaZFC.SetTheory.Internal.rb_conj_m #[body], prop, proof }
  | `(setFormula| ⋁ˡ $i:ident ∈ $l:term, $p:setFormula) => do
    let list ← Term.elabTerm l none
    let lt ← whnf (← inferType list)
    unless lt.isAppOf ``List do throwErrorAt l "有限析取要求 List"
    withLocalDeclD i.getId lt.appArg! fun j => do
      let r ← readBody s p
      let φLam ← mkLambdaFVars #[j] r.formula
      let pLam ← mkLambdaFVars #[j] r.prop
      let hLam ← mkLambdaFVars #[j] r.proof
      let proof ← mkAppOptM ``sp_any_sat_l #[none, some s.model, some s.stage, none, some s.env, some list, some φLam, some pLam, some hLam]
      let some (_, rhs) := (← inferType proof).iff? | throwError "析取规则类型错误"
      return { formula := ← mkAppM ``sp_any_m #[list, φLam], prop := rhs, proof }
  | _ => throwError "此记号尚无双向读法；可用 set_predicate_rule 登记其满足性定理"

private partial def readBinders (s : Scope) (all : Bool) (xs : List Ident) (p : Syntax) : TermElabM ReadOut := do
  match xs with
  | [] => readBody s p
  | _ =>
    let dom ← mkAppM ``Structure.Domain #[s.model]
    let k := if xs.length >= 8 then 8
             else if xs.length >= 6 then 6
             else if xs.length >= 4 then 4
             else if xs.length >= 3 then 3
             else if xs.length >= 2 then 2
             else 1
    let chunk := xs.take k
    let rest := xs.drop k
    let decls := chunk.toArray.map fun x => (x.getId, dom)
    withLocalDeclsDND decls fun vs => do
      let mut sCur := s
      for x in chunk, v in vs do
        sCur ← extend sCur x.getId v
      let r ← readBinders sCur all rest p
      let mut outFormula := r.formula
      let wrapCtor := if all then ``Definitional.Formula.forallE else ``Definitional.Formula.existsE
      for _ in chunk do
        outFormula ← mkAppM wrapCtor #[outFormula]
      let mut outProp := r.prop
      for v in vs.reverse do
        outProp ← if all then mkForallFVars #[v] outProp
                  else mkAppM ``Exists #[← mkLambdaFVars #[v] outProp]
      let propLam ← mkLambdaFVars vs r.prop
      let prfLam ← mkLambdaFVars vs r.proof
      let thmNm := match all, k with
        | true, 8 => ``sp_all8 | true, 6 => ``sp_all6 | true, 4 => ``sp_all4
        | true, 3 => ``sp_all3 | true, 2 => ``sp_all2 | true, _ => ``sp_all1
        | false, 8 => ``sp_ex8 | false, 6 => ``sp_ex6 | false, 4 => ``sp_ex4
        | false, 3 => ``sp_ex3 | false, 2 => ``sp_ex2 | false, _ => ``sp_ex1
      let fullPrf ← mkAppOptM thmNm #[some s.model, some s.stage, none, some s.env, some r.formula, some propLam, some prfLam]
      return { formula := outFormula, prop := outProp, proof := fullPrf }

private partial def readBound (s : Scope) (all : Bool) (x : Ident) (a p : Syntax) : TermElabM ReadOut := do
  -- 界在外层作用域求值，哪怕它与新变量同名。
  let bound ← readTerm s a
  let dom ← mkAppM ``Structure.Domain #[s.model]
  if s.stage == mkNatLit 1 then
    let some (_, _, bVal) := (← inferType bound.eqn).eq? | throwError "界项等式类型错误"
    withLocalDeclD x.getId dom fun xv => do
      let t ← extend s x.getId xv
      let r ← readBody t p
      let memProp ← mkAppM ``Structure.mem #[s.model, xv, bVal]
      let propInner ← if all then mkArrow memProp r.prop else mkAppM ``And #[memProp, r.prop]
      let prop ← if all then mkForallFVars #[xv] propInner else mkAppM ``Exists #[← mkLambdaFVars #[xv] propInner]
      let qLam ← mkLambdaFVars #[xv] r.prop
      let hLam ← mkLambdaFVars #[xv] r.proof
      let thmNm := if all then ``sp_forallMem_sat_l else ``sp_existsMem_sat_l
      let fullPrf ← mkAppOptM thmNm #[some s.model, none, some s.env, some bound.term, some bVal,
        some r.formula, some qLam, some bound.eqn, some hLam]
      let outFormula ← mkAppM (if all then ``Formula.forallMem else ``Formula.existsMem) #[bound.term, r.formula]
      return { formula := outFormula, prop, proof := fullPrf }
  else
    let outer ← mkFreshUserName `bound
    let sOuter : Scope := { s with vars := (outer, bound) :: s.vars, cache := ← IO.mkRef {} }
    withLocalDeclD x.getId dom fun xv => do
      let t ← extend sOuter x.getId xv
      let guard ← readRule t ``sp_mem_sat_l
        #[← lookupVar t x, ← lookupVar t (mkIdent outer)] true
      let r ← readBody t p
      let φInner ← mkAppM (if all then ``Definitional.Formula.imp else ``Definitional.Formula.conj) #[guard.formula, r.formula]
      let propInner ← if all then mkArrow guard.prop r.prop else mkAppM ``And #[guard.prop, r.prop]
      let prfInner ← mkAppOptM (if all then ``sp_imp_sat_l else ``sp_conj_sat_l)
        #[some s.model, some s.stage, none, some t.env, some guard.formula, some r.formula,
          some guard.prop, some r.prop, some guard.proof, some r.proof]
      let rhsLam ← mkLambdaFVars #[xv] propInner
      let prfLam ← mkLambdaFVars #[xv] prfInner
      let prop ← if all then mkForallFVars #[xv] propInner else mkAppM ``Exists #[rhsLam]
      let thmNm := if all then ``sp_all1 else ``sp_ex1
      let fullPrf ← mkAppOptM thmNm #[some s.model, some s.stage, none, some s.env, some φInner, some rhsLam, some prfLam]
      let outFormula ← mkAppM (if all then ``Definitional.Formula.forallE else ``Definitional.Formula.existsE) #[φInner]
      return { formula := outFormula, prop, proof := fullPrf }

private partial def readRow (s : Scope) (all : Bool) (id : Ident) (size : Expr) (p : Syntax) : TermElabM ReadOut := do
  unless s.stage == mkNatLit 1 do throwError "记录量词仅用于阶段 1"
  let idx := mkApp (mkConst ``Fin) size
  withLocalDeclD id.getId (← mkArrow idx (← mkAppM ``Structure.Domain #[s.model])) fun v => do
    let env ← mkAppM ``sp_front_d #[s.env, v]
    -- 行量词使用已导入的记录语言规则，从而保留既有公式编码及其坐标次序。
    let old (t h : Expr) := do
      let eqn ← mkAppM `YesMetaZFC.SetTheory.Internal.rb_old_eval_l #[s.env, v, t]
      let some (_, lhs, _) := (← inferType eqn).eq? | throwError "需要旧项的取值等式"
      return (⟨lhs.appArg!, ← mkEqTrans eqn h⟩ : Entry)
    let names := (collectVarNames s).foldl (fun acc nm => if acc.contains nm then acc else acc.push nm) #[]
    let vars ← names.toList.mapM fun n => do
      let some a ← lookupVar? s n | throwError "未绑定的集合变量 {n}"
      let t ← whnf (← inferType a.term)
      if !t.isForall then return (n, ← old a.term a.eqn)
      withLocalDeclD `i t.bindingDomain! fun i => do
        let e ← old ((mkApp a.term i).headBeta) ((mkApp a.eqn i).headBeta)
        return (n, ⟨← mkLambdaFVars #[i] e.term, ← mkLambdaFVars #[i] e.eqn⟩)
    let row ← withLocalDeclD `i idx fun i => do
      let eqn ← mkAppM ``sp_front_slot_l #[s.env, v, i]
      let some (_, lhs, _) := (← inferType eqn).eq? | throwError "需要坐标取值等式"
      return (⟨← mkLambdaFVars #[i] lhs.appArg!, ← mkLambdaFVars #[i] eqn⟩ : Entry)
    let cache ← IO.mkRef {}
    let r ← readBody { s with env, vars := (id.getId, row) :: vars, parent := none, cache } p
    let lemmaName := if all then `YesMetaZFC.SetTheory.Internal.rb_forall_sat_l
                     else `YesMetaZFC.SetTheory.Internal.rb_exists_sat_l
    let h ← mkAppOptM lemmaName #[some s.model, none, some size, some s.env, some r.formula]
    let prf ← mkLambdaFVars #[v] r.proof
    let eqn ← mkAppM (if all then ``forall_congr' else ``exists_congr) #[prf]
    let proof ← mkAppM ``Iff.trans #[h, eqn]
    let prop ← if all then mkForallFVars #[v] r.prop else mkAppM ``Exists #[← mkLambdaFVars #[v] r.prop]
    let some (lhsH, _) := (← inferType h).iff? | throwError "记录量词规则类型错误"
    let outFormula := lhsH.appArg!
    return { formula := outFormula, prop, proof }
end

/-- 保留作者列出的对象参数；结构、编码约定和解释只在实际用到的声明中出现。 -/
private def publish (name : Name) (sectionVars args : Array Expr) (body result : Expr)
    (isProof := false) (explicitArgs : Array Name := #[]) : TermElabM Expr := do
  let mut val ← mkLambdaFVars args (← instantiateMVars body)
  let mut ty ← mkForallFVars args (← instantiateMVars result)
  let mut used := #[]
  for x in sectionVars.reverse do
    if val.containsFVar x.fvarId! || ty.containsFVar x.fvarId! then
      val ← mkLambdaFVars #[x] val
      ty ← mkForallFVars #[x] ty
      if explicitArgs.contains (← x.fvarId!.getUserName) then
        val := .lam val.bindingName! val.bindingDomain! val.bindingBody! .default
        ty := .forallE ty.bindingName! ty.bindingDomain! ty.bindingBody! .default
      used := used.push x
  val ← instantiateMVars val
  ty ← Term.levelMVarToParam (← instantiateMVars ty)
  val ← instantiateMVars val
  if val.hasMVar || ty.hasMVar || val.hasFVar || ty.hasFVar || val.hasSorry then
    throwError "声明 {name} 的项或前提尚未闭合"
  let us := ((collectLevelParams {} ty).collect val).params.toList
  if isProof then
    addDecl (.thmDecl { name, levelParams := us, type := ty, value := val })
  else
    let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) val + 1)
    addDecl (.defnDecl (mkDefinitionValEx name us ty val hints .safe [name]))
    modifyEnv fun env => addNoncomputable env name
  enableRealizationsForConst name
  return mkAppN (mkConst name (us.map Level.param)) used.reverse

private def reuseMeaning (name : Name) (values : Array Expr) (q : Expr) (scope : Array Expr) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels name
  let (xs, _, _) ← forallMetaTelescope (← inferType c)
  unless values.size ≤ xs.size do throwError "{name} 的对象参数个数不符"
  let n := xs.size - values.size
  for x in xs.extract n xs.size, v in values do
    unless ← isDefEq (← inferType x) (← inferType v) do throwError "{name} 的对象参数类型不符"
    x.mvarId!.assign v
  for x in xs.extract 0 n do
    unless ← x.mvarId!.isAssigned do
      let decl ← x.mvarId!.getDecl
      let candidates ← scope.filterM fun a => withoutModifyingState <| do isDefEq decl.type (← inferType a)
      let same ← candidates.findM? fun a => do return a.isFVar && (← a.fvarId!.getUserName) == decl.userName
      if let some a := same <|> (if candidates.size == 1 then candidates[0]? else none) then
        discard <| isDefEq decl.type (← inferType a)
        x.mvarId!.assign a
  unless ← isDefEq (mkAppN c xs) q do throwError "生成的模型命题与现有定义 {name} 不定义相等"
  instantiateMVars (mkAppN c (xs.extract 0 n))

private def declarePredicate (sectionVars : Array Expr) (sem syn sat : Name) (semArgs explicitArgs : Array Name)
    (fixed : Bool) (ids : Array (TSyntax `spParam))
    (m : Ident) (stageStx : Option Term) (inputs : Array Term) (body : Syntax) : TermElabM Unit := do
  let stage ← match stageStx with
    | some t => Term.elabTermEnsuringType t (mkConst ``Nat)
    | none => pure (mkNatLit 1)
  let model ← Term.elabTerm m none
  -- 与普通 Lean 声明一样，把未显式命名的模型宇宙泛化为参数。
  discard <| Term.levelMVarToParam (← inferType model)
  let domain ← mkAppM ``Structure.Domain #[model]
  let dataArgs ← inputs.mapM fun i => Term.elabTerm i none
  Term.synthesizeSyntheticMVarsNoPostponing
  let dataArgs ← dataArgs.mapM instantiateMVars
  let formals ← ids.mapM fun stx => do
    if let `(spParam| $id:ident :index[$g:term]) := stx then
      return (id.getId, some (← Term.elabType g))
    if let `(spParam| $id:ident :env[$k:term]) := stx then
      return (id.getId, some (mkApp (mkConst ``Fin) (← Term.elabTermEnsuringType k (mkConst ``Nat))))
    if let `(spParam| $id:ident :assign[$k:term]) := stx then
      return (id.getId, some (mkApp (mkConst ``Fin) (← Term.elabTermEnsuringType k (mkConst ``Nat))))
    let `(spParam| $id:ident $[: $k:term]?) := stx | throwErrorAt stx "无效参数"
    let idx ← k.mapM fun j => do return mkApp (mkConst ``Fin) (← Term.elabTermEnsuringType j (mkConst ``Nat))
    return (id.getId, idx)
  let names := formals.map Prod.fst
  let isEnv (stx : TSyntax `spParam) := match stx with | `(spParam| $_:ident :env[$_:term]) => true | _ => false
  let isAssign (stx : TSyntax `spParam) := match stx with | `(spParam| $_:ident :assign[$_:term]) => true | _ => false
  let binders (ty : Expr) (depth : Option Expr) := (formals.zip ids).mapM fun ((n, idx), stx) => do
    if let some i := idx then
      if let some d := depth then
        if isEnv stx then return (n, ← mkAppM ``Definitional.TermVector #[i.appArg!,d])
      else if isEnv stx || isAssign stx then return (n, ← mkAppM ``Env #[model, i.appArg!])
      return (n, ← mkArrow i ty)
    return (n, ty)
  unless names.toList.Nodup do throwError "谓词的形式参数有重名"
  let outer ← getLCtx
  let insts ← getLocalInstances
  -- 单行定句把整行视作当前绑定坐标，深度可由一个自然数参数决定。
  let fixedRow := if ids.size == 1 && !isEnv ids[0]! then formals[0]!.2.filter (·.isAppOf ``Fin) else none
  let atDepth := fun (k : Expr → TermElabM Unit) =>
    if fixed then k (fixedRow.map Expr.appArg! |>.getD (mkNatLit ids.size))
    else withLocalDecl `d .implicit (mkConst ``Nat) k
  atDepth fun d => do
    withLocalDeclD `ρ (← mkAppM ``Env #[model, d]) fun env => do
      let tt ← mkAppM ``Definitional.Term #[d]
      withLocalDeclsDND (← binders tt (some d)) fun ts => do
        let ts ← if !fixed then pure ts else if let some i := fixedRow then do
          let row ← withLocalDeclD `j i fun j => do
            mkLambdaFVars #[j] (← mkAppM ``Definitional.Term.bound #[j])
          pure #[row]
        else do
          unless formals.all (·.2.isNone) do throwError "固定深度坐标须为单个项"
          ts.mapIdxM fun j _ => do
            let le ← mkAppM ``Nat.le_add_right #[mkNatLit j, mkNatLit (ids.size - 1 - j)]
            let h ← mkAppM ``Nat.lt_succ_of_le #[le]
            mkAppM ``Definitional.Term.bound #[← mkAppM ``Fin.mk #[mkNatLit j, h]]
        let ev ← ((ts.zip formals).zip ids).mapM fun ((t, _, idx), stx) => do
          if isEnv stx then return ← mkAppM ``Definitional.TermVector.evalEnv #[t,env]
          if let some i := idx then
            return ← withLocalDeclD `j i fun j => do
              mkLambdaFVars #[j] (← mkAppM ``Definitional.Term.eval #[env, mkApp t j])
          instantiateMVars (← mkAppM ``Definitional.Term.eval #[env, t])
        let vars ← (names.zip (ts.zip ev)).toList.mapM fun (n,t,v) => do
          let h ← if v.isLambda then lambdaTelescope v fun js b => do mkLambdaFVars js (← mkEqRefl b)
                   else mkEqRefl v
          return ((n, ⟨t, h⟩) : Name × Entry)
        let premises ← IO.mkRef #[]
        let cache ← IO.mkRef {}
        let r ← readBody ⟨model, stage, env, dataArgs, vars, none, cache, premises, outer, insts⟩ body
        Term.synthesizeSyntheticMVarsNoPostponing
        let φ ← instantiateMVars r.formula
        let p ← Core.betaReduce (← instantiateMVars r.prop)
        let synArgs := if fixed then #[] else #[d] ++ ts
        let f ← publish syn sectionVars synArgs φ (← mkAppM ``Formula #[stage, d]) false explicitArgs
        let g ← withLocalDeclsDND (← binders domain none) fun vs => do
          let readers ← (vs.zip ids).mapM fun (v, stx) => do
            if isAssign stx then mkAppM ``Env.bound #[v] else pure v
          let q := readValues env ts readers p
          let q ← if let some pos := ids.findIdx? (fun t => isEnv t || isAssign t) then do
              let free ← mkAppM ``Env.free #[vs[pos]!]
              -- 在量词下压栈只改 bound 部分；自由赋值由显式环境参数给出。
              Meta.transform q (post := fun e => do
                if e.isAppOf ``Env.free && (← isDefEq e (← mkAppM ``Env.free #[env])) then
                  return .done free
                return .done e)
            else pure q
          if (← getEnv).contains sem then reuseMeaning sem vs q (dataArgs ++ sectionVars)
          else publish sem sectionVars vs q (mkSort .zero) false semArgs
        let values ← (ev.zip ids).mapM fun (v, stx) => do
          if isAssign stx then mkAppM ``Env.mk #[v, ← mkAppM ``Env.free #[env]] else pure v
        let object := mkAppN f synArgs
        let proof ← instantiateMVars r.proof
        let satisfaction ← if stage == mkNatLit 1 then mkAppM ``Formula.satisfies #[env, object]
          else do
            let some (lhs, _) := (← inferType proof).iff? | throwError "读法的可靠性证明须为等价"
            pure (mkApp lhs.appFn! object)
        let goal ← mkAppM ``Iff #[satisfaction, mkAppN g values]
        let hs ← premises.get
        let decls ← hs.mapM fun h => do
          let t ← instantiateMVars (← inferType h)
          let n := (← h.mvarId!.getDecl).userName
          return (if n.isAnonymous then `h else n, t)
        withLocalDeclsDND decls fun ps => do
          let proof := proof.replace fun e => do ps[← hs.idxOf? e]?
          let args := if fixed then #[env] else #[d,env] ++ ts
          discard <| publish sat sectionVars (ps ++ args) proof goal true

elab_rules : command
  | `($[$doc:docComment]? $[private%$priv]? set_predicate $[existing%$reuse]? $sem $[[$ys,*]]? / $syn $[[$xs,*]]? ($ids*) $[bound%$fixed]? in $m $[at_stage $stage:term]?
      $[using $inputs,*]? $[satisfies $readName:ident]? := ⟪$body⟫) => do
    let ns ← getCurrNamespace
    let f := syn.getId
    let .str pre last := f | throwErrorAt syn "需要一个公式名"
    let env ← getEnv
    let qualify := fun n => if priv.isSome then mkPrivateName env (ns ++ n) else ns ++ n
    let sat := qualify ((readName.map (·.getId)).getD (pre.str ((last.dropSuffix "_m").toString ++ "_sat_l")))
    let semName ← if reuse.isSome then liftCoreM (realizeGlobalConstNoOverloadWithInfo sem)
                  else pure (qualify sem.getId)
    let closed := (qualify f).appendAfter "_freeClosed"
    if env.contains closed then throwErrorAt syn "闭合性定理 {closed} 已存在"
    try
      let explicitArgs := (xs.map (·.getElems) |>.getD #[]).map (·.getId)
      let semArgs := (ys.map (·.getElems) |>.getD #[]).map (·.getId)
      runTermElabM fun vars => declarePredicate vars semName (qualify f) sat semArgs explicitArgs fixed.isSome ids m stage
        (inputs.map (·.getElems) |>.getD #[]) body
      if let some d := doc then
        let documented := if env.contains semName then qualify f else semName
        runTermElabM fun _ => addDocString documented (mkNullNode #[]) d
      elabCommand (← `(derive_free_closed $syn))
      unless (← getEnv).contains closed do
        throwErrorAt syn "无法从子公式导出自由闭合性"
      unless env.contains semName && !(getAliases env (ruleKey semName) false).isEmpty do
        registerRule semName sat
    catch e =>
      setEnv env
      throw e

end YesMetaZFC.SetTheory.Surface
