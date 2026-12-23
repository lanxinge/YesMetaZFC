import YesMetaZFC.Tactic.Slim.Sweep

/-! # 化简器中的同头收缩

保留 Lean 对子项的遍历、依赖同余和使用记录。单条规则可先收缩根部。
多条规则保留后序遍历，只有当前根部没有竞争规则时才合并连续重写。
-/

open Lean Meta Elab Tactic
namespace YesMetaZFC.Tactic.Slim.Chain

structure Plan where
  rule : Sweep.Pattern
  several : Bool

private def recognize (env : Environment) (th : Meta.SimpTheorem) (many : Bool) : Option Sweep.Pattern := do
  guard (th.post && !th.perm && !th.rfl && th.proof.isConst)
  let .decl n true false := th.origin | none
  guard (n == th.proof.constName!)
  let some (.thmInfo d) := env.find? n | none
  if many then
    let some (_,a,b) := d.type.getForallBody.eq? | none
    guard (b.isApp && a.getAppFn == b.getAppFn)
  Sweep.prepare? d

def eligible? (pack : MkSimpContextResult) : CoreM (Option Plan) := do
  let env ← getEnv
  let several := pack.simpArgs.size > 1
  let mut selected := none
  for (_,arg) in pack.simpArgs do
    let .addEntries entries := arg | return none
    if selected.isSome then continue
    let #[.thm th] := entries | continue
    if let some r := recognize env th several then selected := some (Plan.mk r several)
  return selected

/-- 多规则场合以原生索引为准。若有任何竞争或前置规则，就保留原来的调度。 -/
private def unique (n : Name) (e : Expr) : Simp.SimpM Bool := do
  let mut ok := false
  for ts in (← Simp.getContext).simpTheorems do
    unless (← Simp.withSimpIndexConfig <| ts.pre.getMatchWithExtra e).isEmpty do return false
    for (th, extra) in ← Simp.withSimpIndexConfig <| ts.post.getMatchWithExtra e do
      if ok || extra != 0 || th.origin != .decl n || ts.erased.contains th.origin then return false
      ok := true
  return ok

private def chain (p₀ : Plan) (e : Expr) : Simp.SimpM (Option Simp.Result) := do
  let r := p₀.rule
  if e.hasMVar || e.hasLooseBVars then return none
  if p₀.several && !(← unique r.name e) then return none
  let some (next,p) ← Sweep.step r e | return none
  let mut v := next
  let mut steps := #[(v,p)]
  -- 每一轮至少消去原式中的一个构造层。
  for _ in [:e.approxDepth.toNat] do
    if p₀.several && !(← unique r.name v) then break
    let some (z,k) ← Sweep.step r v | break
    steps := steps.push (z,k)
    v := z
  let h ← Proof.chain e steps
  check h
  let some (_,x,y) := (← inferType h).eq? | return none
  unless (← isDefEq e x) && (← isDefEq y v) do return none
  return some {expr := v,proof? := some h}

private def compress (p : Plan) (next : Simp.Simproc) : Simp.Simproc := fun e => do
  let r := p.rule
  if e.isAppOfArity r.head r.arity then
    let val ← try chain p e
      catch ex =>
        if ex.isRuntime || ex.isInterrupt then throw ex
        pure none
    if let some x := val then
      Simp.recordSimpTheorem (.decl r.name)
      return .visit x
  next e

def normal (pack : MkSimpContextResult) (ctx : Simp.Context) (pat : Option Plan)
    (e : Expr) (cache : Simp.State := {}) : MetaM (Simp.Result × Simp.State) := do
  let some r := pat | return ← Meta.simpCore e ctx pack.simprocs (s := cache)
  let base := Simp.mkDefaultMethodsCore pack.simprocs
  let methods := if r.several then {base with post := compress r base.post}
    else {base with pre := compress r base.pre}
  Simp.mainCore e ctx cache methods

end YesMetaZFC.Tactic.Slim.Chain
