import YesMetaZFC.Tactic.Witness.Maps
import YesMetaZFC.SetTheory.Ord.Natural

/-!
# 已有标准构造的局部见证

限制和恒等映射使用图本身的解释。后继由 KP 构造，最小归纳集在 ZF 层构造。
这些见证只给出存在定理提供的规格，不能由自双射性质反推逐点恒等。
-/

namespace YesMetaZFC.SetTheory.Witness
open Lean Meta Elab Tactic

private def takeStandard (D h : Ident) (proof : Expr) : TacticM Unit := do
  if D.getId == h.getId then throwErrorAt h "见证与证据需要不同名字"
  let p ← Term.exprToSyntax proof
  evalTactic (← `(tactic| obtain_dep ⟨$D:ident, $h:ident⟩ := $p))

private def standardGraph (D h : Ident) (F : Term) (part interp via? : Option Term) :
    TacticM Unit := withMainContext do
  let c ← contextFor F interp
  let b := c.b
  let some z := (← c.i.facts b.m via?).getZF b | throwErrorAt F "需要该模型的 ZF 证据"
  let I ← match c.hint with
    | some I => pure I
    | none => c.i.pick b (← c.i.codings b) none F none (if part.isSome then some b.src else none)
  let proof ← match part with
    | some s => do
      let a ← c.i.read s b.dom
      pure (b.app ``ZF.exists_restriction #[z,I.conv,I.interp,b.src,a])
    | none => pure (b.app ``ZF.exists_identityBijection #[z,I.conv,I.interp,b.src])
  takeStandard D h proof

syntax "obtainₛ " ident ", " ident " := " "⟪" term:max " ↾ " term:max "⟫"
    (" using " term:max)? (&" via " term)? : tactic
syntax "obtainₛ " ident ", " ident " := " "⟪" "idₛ" "(" term ")" "⟫"
    (" using " term:max)? (&" via " term)? : tactic
syntax "obtainₛ " ident ", " ident " := " "⟪" "succₛ" "(" term ")" "⟫"
    (&" via " term)? : tactic
syntax "obtainₛ " ident ", " ident " := " "⟪" "ωₛ" "[" term "]" "⟫"
    (&" via " term)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$F:term ↾ $X:term⟫ $[using $I:term]? $[via $e:term]?) =>
  standardGraph D h F (some X) I e
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪idₛ($X:term)⟫ $[using $I:term]? $[via $e:term]?) =>
  standardGraph D h X none I e
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪succₛ($X:term)⟫ $[via $e:term]?) => withMainContext do
  let c ← contextFor X none
  let some k := (← c.i.facts c.b.m e).getKP c.b | throwErrorAt X "需要该模型的 KP 证据"
  takeStandard D h (c.b.app ``KP.exists_successor #[k,c.b.src])
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪ωₛ[$M:term]⟫ $[via $e:term]?) => withMainContext do
  let i ← indexCtx (← getLCtx) (← getRef)
  let m ← i.read M
  let facts ← i.facts m e
  let z ← match facts.zf, facts.zfc with
    | some z, _ => pure z
    | _, some c => mkAppM ``ZFC.models_zf_l #[c]
    | _, _ => throwErrorAt M "需要该模型的 ZF 证据"
  takeStandard D h (← mkAppM ``ZF.exists_omega #[z])

end YesMetaZFC.SetTheory.Witness
