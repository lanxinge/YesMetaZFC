import YesMetaZFCMathlib.Prove
import YesMetaZFC.Tactic.Shallow.Report
import YesMetaZFC.SetTheory.Shallow.Universe

/-! # 从一个定理名生成一阶闭句、模型证明和理论推导 -/
namespace YesMetaZFC.Tactic.Shallow
open Lean Meta Elab Command
open SetTheory SetTheory.Shallow SetTheory.InnerModel SetTheory.Definitional.Project

private def getPlan (id : Ident) : CommandElabM Plan := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM <| inspectTheorem name

private def basisSyntax (b : Basis) : MacroM (Term × Term) := do
  match b with
  | .ext => return (← `(Basis.ext), ← `(SetTheory.Theory.singleton Axioms.extensionality))
  | .pair => return (← `(Basis.pair), ← `(pairTheory_m))
  | .kp => return (← `(Basis.kp), ← `(SetTheory.KP))
  | .zf => return (← `(Basis.zf), ← `(SetTheory.ZF))
  | .zfc => return (← `(Basis.zfc), ← `(SetTheory.ZFC))
  | .inaccOmega => return (← `(Basis.inaccOmega), ← `(ceiling_m))

/-- 一条声明报错就停下，保留原错误位置，避免后续声明引用错误恢复产生的占位。 -/
private def emit (cmd : Syntax) : CommandElabM Unit := do
  let before := (← get).messages.toList.length
  elabCommand cmd
  if ((← get).messages.toList.drop before).any (·.severity == .error) then
    throwAbortCommand

private def describe (p : Plan) (sem syn : Ident) (m : Ident) : CommandElabM Unit := do
  let body ← liftMacroM p.formula
  if p.usesPair then
    let i := mkIdent `srPair
    emit (← `(variable {$m : SetTheory.Structure} ($i : kpair_convention_l.Interpretation $m) in
      set_predicate $sem / $syn () bound in $m using $i := ⟪$body⟫))
  else
    emit (← `(variable {$m : SetTheory.Structure} in
      set_predicate $sem / $syn () bound in $m := ⟪$body⟫))

private def generate (p : Plan) (id base : Ident) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let mk := fun suffix => mkIdentFrom base (base.getId.appendAfter suffix)
  let sem := mk "_d"
  let syn := mk "_body_m"
  let sat := mk "_body_sat_l"
  let closed := mk "_body_m_freeClosed"
  let sent := mk "_m"
  let model := mk "_model_l"
  let valid := mk "_l"
  let deriv := mk "_derives_m"
  for name in [sem,syn,sat,closed,sent,model,valid,deriv] do
    checkNotAlreadyDeclared (ns ++ name.getId)
  let (basis, theory) ← liftMacroM (basisSyntax p.strength)
  let m := mkIdent `srM
  let h := mkIdent `srTheory
  let ρ := mkIdent `srFree
  describe p sem syn m
  let satName := ns ++ sat.getId
  let ext ← liftTermElabM do
    let info ← getConstInfo satName
    forallTelescope info.type fun xs _ => xs.anyM fun x => do
      return (← inferType x).isAppOf ``Extensional
  emit (← `(noncomputable def $sent : Sentence := Sentence.ofFormula $syn $closed))
  let mut meaning ← `($sem (srM := $m))
  let mut reading : Term := sat
  if p.usesPair then
    let i ← liftMacroM (p.pairs h)
    meaning ← `($sem $i)
    reading ← `($reading $i)
  if ext then reading ← `($reading $h.1)
  let proof ← liftMacroM (p.modelProof id h)
  if let some level := p.fixed then
    -- 在原定理的固定宇宙中直接应用它。经同构、完备性及可靠性获得任意模型的读法。
    let u ← `(level| $(quote level):num)
    emit (← `(theorem $deriv : Definitional.Project.Derives $theory $sent := by
      have law : SemanticallyEntails.{$u} $theory $sent := by
        intro $m $h $ρ
        apply ($reading ⟨Fin.elim0, $ρ⟩).mpr
        exact $proof
      exact Basis.derive_any_m $basis law))
    emit (← `(theorem $valid : SemanticallyEntails $theory $sent :=
      fun _ hm => FirstOrderSemantics.sound_l hm $deriv))
    emit (← `(theorem $model {$m : SetTheory.Structure} ($h : Structure.Models $m $theory) :
        $meaning := by
      obtain ⟨x⟩ := Structure.nonempty $m
      let $ρ := fun _ : FreeVarId => x
      exact ($reading ⟨Fin.elim0, $ρ⟩).mp ($valid $m $h $ρ)))
    liftTermElabM (checkFoundation (ns ++ model.getId))
  else
    emit (← `(theorem $model {$m : SetTheory.Structure} ($h : Structure.Models $m $theory) :
        $meaning := $proof))
    emit (← `(theorem $valid : SemanticallyEntails $theory $sent := by
      intro $m $h $ρ
      exact ($reading ⟨Fin.elim0, $ρ⟩).mpr ($model $h)))
    emit (← `(theorem $deriv : Definitional.Project.Derives $theory $sent :=
        Basis.derives_m $basis $valid))
  liftTermElabM (checkFoundation (ns ++ deriv.getId))
  logInfoAt id m!"{p.source} → {sent.getId}，{p.strength.title}，{p.witnesses.size + p.internal} 个内部见证，推导 {deriv.getId}"

/-- 查看载体、候选理论及将要核验的对象公式。 -/
elab "#shallowₛ " id:ident : command => do
  let p ← getPlan id
  logInfoAt id p.report

private def ceiling (id : Ident) : CommandElabM Basis :=
  match id.getId with
  | `Ext => pure .ext
  | `Pair => pure .pair
  | `KP => pure .kp
  | `ZF => pure .zf
  | `ZFC => pure .zfc
  | `ZFCω => pure .inaccOmega
  | _ => throwErrorAt id "可选上限为 Ext、Pair、KP、ZF、ZFC 或 ZFCω"

/-- 为定理生成固定闭句和推导。允许改名以便在同一命名空间使用同名引理。 -/
syntax "shallowₛ " ident (&" as " ident)? (&" within " ident)? : command
elab_rules : command
| `(shallowₛ $id:ident $[as $aliasName:ident]? $[within $limit:ident]?) => do
  let p ← getPlan id
  let cap ← limit.mapM ceiling
  if p.strength.level > (cap.getD .inaccOmega).level then
    throwErrorAt id "已知构造需要 {p.strength.title}，超过指定上限。\n{p.report}"
  let base := aliasName.getD (mkIdentFrom id (Name.mkSimple p.source.getString!))
  -- 同步核验全部生成物。命令失败时同时撤销声明、别名与谓词登记。
  let before ← get
  try
    withScope (fun s => {s with opts := s.opts.setBool `Elab.async false}) do
      generate p id base
  catch ex =>
    let log := (← get).messages
    set {before with messages := log}
    throw ex

end YesMetaZFC.Tactic.Shallow
