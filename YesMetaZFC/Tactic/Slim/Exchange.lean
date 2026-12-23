import YesMetaZFC.Tactic.Slim
import YesMetaZFC.SetTheory.Definitional.Project
import Lean.Meta.LitValues

/-! # 有限赋值重排

这是可选的上层扩展。用变量在两个环境中的实际取值确定索引映射，
再检查重命名后的语法确为原语法。整个过程不需解释公式或假设模型满足公理。
-/

open Lean Meta Elab Tactic
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
namespace YesMetaZFC.Tactic.Slim.Exchange
universe u

private def cons {m n : Nat} (i : Fin m) (p : Fin n → Fin m) : Fin (n+1) → Fin m :=
  Fin.cases i p

private def rest {α : Type u} {n : Nat} (f : Fin (n+1) → α) : Fin n → α :=
  fun i => f i.succ

private theorem empty_l {α : Type u} (f g : Fin 0 → α) : f = g :=
  funext fun i => i.elim0

private theorem step_l {α : Type u} {n : Nat} (f g : Fin (n+1) → α)
    (h : f 0 = g 0) (k : rest f = rest g) : f = g := by
  funext i
  exact Fin.cases h (fun j => congrFun k j) i

private theorem exchange_l {M : Structure.{u}} {m n : Nat} (ρ : Env M m) (σ : Env M n)
    (p : Fin n → Fin m) (φ : Formula 1 n)
    (b : (ρ.reindex p).bound = σ.bound) (a : ρ.free = σ.free)
    (h : Formula.satisfies ρ (φ.rename p)) : Formula.satisfies σ φ := by
  have e : ρ.reindex p = σ := Env.mk.injEq .. |>.mpr ⟨b,a⟩
  exact e ▸ (Formula.satisfies_rename ρ p φ).mp h

/-- 环境宽度有上界，不对符号深度做全归约。 -/
private def width (d : Expr) : MetaM Nat := do
  let mut x := d
  for j in [:17] do
    x ← whnf x
    if let some k := x.rawNatLit? then
      if k+j ≤ 16 then return k+j
    if !x.isAppOf ``Nat.succ then break
    x := x.appArg!
  throwUnsupportedSyntax

private def slots (e : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut out := #[]
  for h : j in [:n] do
    let i := toExpr (⟨j, h.upper⟩ : Fin n)
    out := out.push (← whnf (mkApp (mkProj ``Env 0 e) i)).consumeMData
  return out

private def permutation (xs ys : Array Expr) : MetaM Expr := do
  let mut table : Std.HashMap Expr Expr := {}
  for h : j in [:xs.size] do
    if table.contains xs[j] then throwUnsupportedSyntax
    table := table.insert xs[j] (toExpr (⟨j,h.upper⟩ : Fin xs.size))
  let m := mkNatLit xs.size
  let mut p := mkApp (mkConst ``Fin.elim0 [.succ .zero]) (mkApp (mkConst ``Fin) m)
  for j in [:ys.size] do
    let some v := table[ys[ys.size-1-j]!]? | throwUnsupportedSyntax
    p := mkApp4 (mkConst ``cons) m (mkNatLit j) v p
  return p

/-- 用短的逐槽等式组成一次函数外延，尾部只保留指向上层的共享引用。 -/
private def equality (u : Level) (α f g : Expr) (ys : Array Expr) : MetaM Expr := do
  let mut f := f
  let mut g := g
  let mut hs := #[]
  for y in ys do
    let k := mkNatLit (ys.size-1-hs.size)
    let pf ← mkEqRefl y
    hs := hs.push (mkApp5 (mkConst ``step_l [u]) α k f g pf)
    let next := mkApp2 (mkConst ``rest [u]) α k
    f := mkApp next f
    g := mkApp next g
  let mut r := mkApp3 (mkConst ``empty_l [u]) α f g
  for a in hs.reverse do r := mkApp a r
  return r

private def plan (src dst h : Expr) : MetaM Expr := do
  let M := dst.appFn!.appFn!.appFn!.appArg!
  let α := mkProj ``Structure 0 M
  let ρ := src.appFn!.appArg!
  let σ := dst.appFn!.appArg!
  let fr := mkProj ``Env 1 ρ
  unless ← isDefEq fr (mkProj ``Env 1 σ) do throwUnsupportedSyntax
  let m ← width src.appFn!.appFn!.appArg!
  let n ← width dst.appFn!.appFn!.appArg!
  if m == 0 || n == 0 then throwUnsupportedSyntax
  let xs ← slots ρ m
  let ys ← slots σ n
  let p ← permutation xs ys
  let u := dst.getAppFn.constLevels!.head!
  let partialProof := mkAppN (mkConst ``exchange_l [u]) #[M,mkNatLit m,mkNatLit n,ρ,σ,p,dst.appArg!]
  let some (_,f,g) := (← inferType partialProof).bindingDomain!.eq? | throwUnsupportedSyntax
  let b ← equality u α f g ys
  let q := mkApp2 partialProof b (← mkEqRefl fr)
  let expected := (← inferType q).bindingDomain!
  unless ← isDefEq expected.appArg! src.appArg! do throwUnsupportedSyntax
  check q
  return mkApp q h

@[scoped tactic Lean.Parser.Tactic.simpa, no_fallback]
def evalExchange : Tactic := fun s => withMainContext do
  let z := s[3]
  unless s[1].isNone && s[2].isNone && z[0][0].isNone && z[1].isNone && z[2].isNone &&
      !z[4].isNone && z[4][1].isIdent && !(tactic.simp.trace.get (← getOptions)) do throwUnsupportedSyntax
  let dst := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  unless dst.isAppOfArity ``Formula.satisfies 4 && !dst.hasMVar do throwUnsupportedSyntax
  let some h ← Term.isLocalIdent? z[4][1] | throwUnsupportedSyntax
  let src := (← instantiateMVars (← inferType h)).consumeMData.headBeta.consumeMData
  unless src.isAppOfArity ``Formula.satisfies 4 && !src.hasMVar &&
      src != dst && src.getAppFn == dst.getAppFn &&
      src.appFn!.appFn!.appFn!.appArg! == dst.appFn!.appFn!.appFn!.appArg! &&
      src.appArg!.getAppFn.isConst && src.appArg!.getAppFn == dst.appArg!.getAppFn do
    throwUnsupportedSyntax
  let ctx ← readThe Core.Context
  let cap := (← IO.getNumHeartbeats)-ctx.initHeartbeats+5000000
  if ctx.maxHeartbeats != 0 && cap ≥ ctx.maxHeartbeats then throwUnsupportedSyntax
  let q ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => {c with maxHeartbeats := cap}) (plan src dst h))
    (fun ex => do
      if ex.isInterrupt then throw ex
      Core.checkMaxHeartbeats "Exchange"
      throwUnsupportedSyntax)
  unless z[3].isNone do
    let args := z[3][0].setKind nullKind
    let simp := mkNode ``Lean.Parser.Tactic.simp #[s[0],z[0],z[1],z[2],args,mkNullNode]
    discard <| mkSimpContext simp (eraseLocal := false)
  discard <| Term.addTermInfo z[4][1] h (lctx? := ← getLCtx)
  closeMainGoal `simpa q

end YesMetaZFC.Tactic.Slim.Exchange
