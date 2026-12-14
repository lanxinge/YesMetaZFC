import Lean.Elab.Term

/-! # 从已有证明中恢复原核推导树 -/

namespace YesMetaZFC.Model.Zermelo
open Lean

open Lean Meta in
partial def rs_head (e : Expr) : MetaM Expr := withTransparency .all do
  let e ← whnf e
  let .const n us := e.getAppFn | return e
  match ← getConstInfo n with
  | .thmInfo d => rs_head (mkAppN (d.value.instantiateLevelParams d.levelParams us) e.getAppArgs)
  | .recInfo d =>
    let a := e.getAppArgs
    let j := d.getMajorIdx
    if h : j < a.size then
      let v ← rs_head a[j]
      if v != a[j] then return ← rs_head (mkAppN e.getAppFn (a.set j v))
    return e
  | _ => return e
open Lean Elab Term in
elab "rs_reify " t:term : term => do
  let e ← rs_head (← elabTerm t none)
  unless e.getAppFn.isConstOf ``Nonempty.intro do throwError "未得到原核证明树"
  return e.getAppArgs.back!

end YesMetaZFC.Model.Zermelo
