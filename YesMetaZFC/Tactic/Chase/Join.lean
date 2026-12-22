import Lean.LabelAttribute
import YesMetaZFC.Tactic.Flow.Index

/-! # 交换图追踪的规则与连接

全称项中的对象列是匹配变量，证明列是需要连接的关系。
将合取、存在前件拆为关系时，同时保存按原类型组装前件的证明。
目标也编译为同一种查询，只有完整匹配才输出见证。
-/
namespace YesMetaZFC.Tactic.Chase
open Lean Meta

initialize registerTraceClass `chase
initialize registerTraceClass `chase.detail

register_option chase.maxSteps : Nat := {
  defValue := 2048
  descr := "一次追图中允许的候选匹配次数" }
register_option chase.maxPoints : Nat := {
  defValue := 64
  descr := "一个分支内至多打开的见证数" }
register_option chase.maxDepth : Nat := {
  defValue := 3
  descr := "新点的最大生成深度，已有存在证据不增加深度" }

initialize openTag : LabelExtension ← registerLabelAttr `chase_open "可按定义拆解的图关系"
initialize projectTag : LabelExtension ← registerLabelAttr `chase_project "从命题结构或合取中读箭头"

def base := `YesMetaZFC.SetTheory
def structN := base ++ `Structure
def inner := base ++ `InnerModel
def pair := structN ++ `PairMember
def entry := inner ++ `Rd_entry_d
def member := structN ++ `mem
def funN := structN ++ `IsSetFunctionFromTo
def ontoN := structN ++ `IsSetSurjectiveOnto
def injN := structN ++ `IsSetInjectionFromTo
def bijN := structN ++ `IsSetBijectionFromTo
def relN := structN ++ `IsSetFunction
def nm (t : Expr) : Name := t.getAppFn.constName?.getD .anonymous
def norm := Flow.front

/-- 只识别真实的 Kuratowski 解释，任意有序对约定仍由原解释区分。 -/
def normAtom (t : Expr) : Expr := Id.run do
  let t := norm t
  if t.isAppOfArity pair 6 then
    let a := t.getAppArgs
    let j := norm a[2]!
    if j.isAppOf (inner ++ `kp_pair_l) || j.isAppOf (base ++ `kpair_interpretation_l) then
      return mkApp4 (mkConst entry t.getAppFn.constLevels!) a[0]! a[3]! a[4]! a[5]!
  return t

def isEdge (t : Expr) : Bool := t.isAppOfArity entry 4 || t.isAppOfArity pair 6

/-- 复合构造器以可约的二元关系缩写保存后段。只查看以点边起始的存在式，
避免为定位复合段而展开任何满足关系或任意对象语言定义。 -/
def relationView (env : Environment) (raw : Expr) : Expr := Id.run do
  let t := norm raw
  if t.getAppNumArgs < 3 || isEdge t || t.isAppOf member then return t
  let .const n us := t.getAppFn | return t
  let some (.defnInfo d) := env.find? n | return t
  let .abbrev := d.hints | return t
  unless d.value.getLambdaBody.isAppOf ``Exists do return t
  let v := (d.value.instantiateLevelParams d.levelParams us).beta t.getAppArgs
  if v.isAppOfArity ``Exists 2 && v.appArg!.isLambda then
    let body := v.appArg!.bindingBody!
    if body.isAppOfArity ``And 2 && isEdge body.appFn!.appArg! then return v
  return t

def unfoldMarked (t : Expr) : MetaM Expr := do
  let t := norm t
  if (openTag.getState (← getEnv)).contains (nm t) then
    if let some body ← unfoldDefinition? t then return norm body
  return t

structure Plan where
  arity : Nat
  needs : Array Expr
  dst : Expr
  proof : Expr
  query : Bool := false
  seed : Array (Option Expr) := #[]
  pair? : Option (Name × Bool) := none
  skipSelf : Bool := false
  deriving Inhabited

structure Vars where
  vals : Array Expr := #[]
  props : Array Expr := #[]
  tys : Array Expr := #[]

/-- 单值性和单射性中，若两个前提取同一行，结论比较的必定是同一列。
普通合取规则仍允许同一证据填入两次。 -/
private def sameColumn (a : Array Expr) (t : Expr) : Bool := Id.run do
  if a.size != 2 then return false
  let some (_,x,y) := t.eq? | return false
  if !x.isBVar || !y.isBVar || !isEdge a[0]! || !isEdge a[1]! then return false
  for u in a[0]!.getAppArgs, v in a[1]!.getAppArgs do
    if (x == u && y == v) || (x == v && y == u) then return true
  return false

def Vars.finish (s : Vars) (dst h : Expr) (query := false) : Option Plan := Id.run do
  let needs := s.tys.map fun t => (normAtom t).abstract s.vals
  let dst := (normAtom dst).abstract s.vals
  if s.props.any fun x => dst.containsFVar x.fvarId! || needs.any (·.containsFVar x.fvarId!) then
    return none
  for i in [:s.vals.size] do
    if !(needs.any (·.hasLooseBVar i)) then return none
  return some ⟨s.vals.size, needs, dst, h.abstract (s.vals ++ s.props), query,#[],none,!query && sameColumn needs dst⟩

/-- 只在蕴涵左侧和合取查询中拆存在量词。这里的局部变量不进入事实表。 -/
partial def input {α : Type} (alt : Option (IO.Ref Nat × (α → α → α))) (s : Vars) (t : Expr)
    (k : Vars → Expr → MetaM α) : MetaM α := do
  let t := relationView (← getEnv) t
  -- 正前提中的析取只需给出一支。限制分解次数，避免多个析取形成指数乘积。
  if let some (fuel,plus) := alt then
    let body ← unfoldMarked t
    if body.isAppOfArity ``Or 2 && (← fuel.get) > 0 then
      fuel.modify (·-1)
      let a := body.appFn!.appArg!
      let b := body.appArg!
      let l ← input alt s a fun s ha => k s (mkApp3 (mkConst ``Or.inl) a b ha)
      let r ← input alt s b fun s hb => k s (mkApp3 (mkConst ``Or.inr) a b hb)
      return plus l r
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    return ← input alt s a fun s ha => input alt s b fun s hb =>
      k s (mkApp4 (mkConst ``And.intro) a b ha hb)
  if t.isAppOfArity ``Exists 2 then
    let ty := t.appFn!.appArg!
    let pred := t.appArg!
    return ← withLocalDeclD `w ty fun w => do
      input alt {s with vals := s.vals.push w} (pred.beta #[w]) fun s hw =>
        k s (mkApp4 (mkConst ``Exists.intro t.getAppFn.constLevels!) ty pred w hw)
  withLocalDeclD `p t fun h =>
    k {s with props := s.props.push h, tys := s.tys.push t} h

def query? (t : Expr) : MetaM (Option Plan) :=
  input none {} t fun s h => pure (s.finish t h true)

def queryOf (t : Expr) : MetaM Plan := do
  let some r ← query? t | throwError "存在见证没有正向约束 {t}"
  return r

/-- 定向等价式的两面。值列与各前提采用同一套反向下标，重建时不再运行合一。 -/
private partial def compileRule (fuel : IO.Ref Nat) (t e : Expr) (s : Vars := {}) : MetaM (Array Plan) := do
  let t ← unfoldMarked t
  if t.isForall then
    if ← isProp t.bindingDomain! then
      return ← input (some (fuel,(· ++ ·))) s t.bindingDomain! fun s h =>
        compileRule fuel (t.bindingBody!.instantiate1 h) (mkApp e h) s
    return ← withLocalDeclD t.bindingName! t.bindingDomain! fun x =>
      compileRule fuel (t.bindingBody!.instantiate1 x) (mkApp e x) {s with vals := s.vals.push x}
  if let some (a,b) := t.iff? then
    let group ← mkFreshId
    let left ← input (some (fuel,(· ++ ·))) s a fun s h => compileRule fuel b (mkApp4 (mkConst ``Iff.mp) a b e h) s
    let right ← input (some (fuel,(· ++ ·))) s b fun s h => compileRule fuel a (mkApp4 (mkConst ``Iff.mpr) a b e h) s
    return (left.map (fun r => {r with pair? := some (group,true)})) ++
      (right.map (fun r => {r with pair? := some (group,false)}))
  if t.isAppOfArity ``And 2 then
    return (← compileRule fuel t.appFn!.appArg! (mkProj ``And 0 e) s) ++
      (← compileRule fuel t.appArg! (mkProj ``And 1 e) s)
  if s.tys.isEmpty || t.isAppOf ``Or || t.isAppOf ``False then return #[]
  if let some r := s.finish t e then return #[r]
  return #[]

def plan (t e : Expr) : MetaM (Array Plan) := do
  compileRule (← IO.mkRef 8) t e

abbrev Bindings := Array (Option Expr)

def Plan.init (p : Plan) : Bindings := if p.seed.isEmpty then Array.replicate p.arity none else p.seed

def filled (xs : Bindings) (t : Expr) : Expr := Id.run do
  if !t.hasLooseBVars then return t
  let vs := xs.mapIdx fun i v => v.getD (mkBVar i)
  return t.instantiate vs

end YesMetaZFC.Tactic.Chase
