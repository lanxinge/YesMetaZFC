import YesMetaZFC.Tactic.Transfer.Reading

/-! # 基于已证明的语义传输定理连接两侧读法 -/
namespace YesMetaZFC.Tactic.Transfer
open Lean Meta

structure Scheme where
  theorem? : Option Name
  guide : Fact
  deriving Inhabited

/-- 规则的强度由实际定理决定。仅找已经导入的声明，不引入理论假设。 -/
def schemes (c : Ctx) (f : Fact) : MetaM (Array Scheme) := do
  let env ← getEnv
  let h := nameOf f.t
  let mut names := #[]
  if h == `YesMetaZFC.Logic.FirstOrder.Formula.LevyEmbedding then
    names := #[h.getPrefix ++ `delta0_absolute,h.getPrefix ++ `sigma1_upward_absolute,
      h.getPrefix ++ `pi1_downward_absolute]
  else if h == smapN then
    names := #[internal ++ `smap_delta_l,internal ++ `smap_source_l]
  else if h == spredN then
    names := #[internal ++ `spred_delta_l,internal ++ `spred_source_l]
  else if h == smemN then names := #[internal ++ `smem_delta_image_l]
  else if h == (internal ++ `Selem_d) then names := #[internal ++ `selem_source_l]
  else if h == (zfc ++ `Structure.TransitiveSet) then names := #[inner ++ `rt_model_delta_l]
  else if f.t.isForall && !(← isProp f.t) then
    names := #[zfc ++ `delta0_image_l,zfc ++ `formula_image_l,zfc ++ `sigma1_image_up_l,zfc ++ `pi1_image_down_l]
  else return #[⟨none,f⟩]
  let mut out := names.filterMap fun n => if env.contains n then some (Scheme.mk (some n) f) else none
  if f.t.isForall then
    if let some h := c.elementary.find? (c.key f.e) then out := out.push ⟨none,h⟩
  return out

abbrev Routes := Array (Array Scheme)

/-- 逐段对齐，方向错误便立即回退。预算只随输入的候选段数增长，不构造路径的笛卡儿积。
已对齐的前缀和它产生的元变量赋值可被下一段共用。 -/
def walk {α : Type} (routes : Routes) (start : α)
    (step : α → Scheme → Bool → Bool → MetaM α) (finish : α → MetaM Expr) : MetaM Expr := do
  let budget := routes.foldl (fun n r => n + 12*r.size) 0
  let used ← IO.mkRef 0
  let best ← IO.mkRef (0, m!"缺少对应传输定理")
  let rec go (rest : List (Array Scheme)) (depth : Nat) (a : α) : MetaM (Option Expr) := do
    match rest with
    | [] =>
      try
        let h ← instantiateMVars (← finish a)
        if h.hasMVar then throwError "传输仍有未确定的对象或证明"
        return some h
      catch ex =>
        if ex.isRuntime || ex.isInterrupt then throw ex
        trace[transfer.detail] "收束失败 {ex.toMessageData}"
        if (← best.get).1 < depth+1 then best.set (depth+1,ex.toMessageData)
        return none
    | layer :: tail =>
      for r in layer do
        for rev in [false,true] do
          if (← used.get) >= budget then return none
          used.modify (·+1)
          let save ← saveState
          try
            let b ← step a r rev tail.isEmpty
            if let some h ← go tail (depth+1) b then return some h
          catch ex =>
            if ex.isRuntime || ex.isInterrupt then throw ex
            trace[transfer.detail] "第 {depth+1} 段失败 {ex.toMessageData}"
            if (← best.get).1 < depth+1 then best.set (depth+1,ex.toMessageData)
          save.restore
      return none
  let v ← go routes.toList 0 start
  trace[transfer] "传输 {routes.size} 段，检视 {← used.get} 个有向候选"
  if let some h := v then return h
  let (_,msg) ← best.get
  if (← used.get) >= budget then throwError "路径分支过多，请用 via 指定更具体的定理。{msg}"
  throwError "{msg}"

def Scheme.open (r : Scheme) : MetaM App := do
  if let some name := r.theorem? then
    let a ← App.named name
    for x in a.xs do
      let t ← inst (← inferType x)
      if (t.isForall && r.guide.t.isForall) || (t.isApp && nameOf t == nameOf r.guide.t) then
        let st ← saveState
        if ← isDefEq t r.guide.t then
          x.mvarId!.assign r.guide.e
          return a
        st.restore
    throwError "无法把 {r.guide.e} 对齐到 {name}"
  let f := r.guide
  if f.t.isForall || f.t.isAppOf ``Iff then return ← App.read f.e
  let t ← whnf f.t
  App.read f.e t

structure Link where
  app : App
  left : Sat
  right : Sat
  both : Bool
  rev : Bool
  deriving Inhabited

def Link.src (l : Link) := if l.rev then l.right else l.left
def Link.dst (l : Link) := if l.rev then l.left else l.right

def Link.of (r : Scheme) (rev : Bool) : MetaM Link := do
  let a ← r.open
  if let some (l,w) := a.body.iff? then
    if let some x := sat? l then
      if let some y := sat? w then return ⟨a,x,y,true,rev⟩
  else if let some h := a.xs.back? then
    if let some x := sat? (← inst (← inferType h)) then
      if let some y := sat? a.body then
        if rev then throwError "单向保持定理不能反向使用"
        let a := {a with xs := a.xs.pop, body := ← mkArrow (← inferType h) a.body}
        return ⟨a,x,y,false,false⟩
  throwError "{a.fn} 的结论没有给出两侧满足关系"

def Link.setup (l : Link) (s : Sat) : MetaM Unit := do
  unify l.left.code s.code
  unify l.right.code s.code
  unify l.left.width s.width
  unify l.right.width s.width

private def certNames (t : Expr) : Array Name := Id.run do
  if !t.isApp then return #[]
  let p := t.appArg!
  let h := nameOf t
  let name := nameOf p
  if !name.isStr || !h.isStr then return #[]
  let raw := name.getString!
  let stem := if raw.endsWith "_m" then (raw.dropEnd 2).toString else raw
  let ends : List String :=
    if h == deltaN || h.getString! == "IsDelta0" then ["_delta_l","_delta0_l","_delta0"]
    else if h == sigmaN || h.getString! == "IsSigma1" then ["_sigma1_l","_sigma_l"]
    else if h.getString! == "IsPi1" then ["_pi1_l","_pi_l"]
    else []
  if h == deltaN then
    if name == (project ++ `Formula.subset) || name == (project ++ `Formula.extensionalEq) then
      return #[deltaN ++ `atom]
    if name == (zfc ++ `Definitional.Formula.mem) then return #[deltaN ++ `mem]
  if h == closedN then return #[name.appendAfter "_freeClosed"]
  return (ends.map fun suffix => name.getPrefix ++ Name.mkSimple (stem ++ suffix)).toArray

/-- 分块赋值与逐点映射交换，无需枚举两侧下标。 -/
theorem map_addCases_l {α : Type u} {β : Type v} {m n : Nat} (f : α → β)
    (x : Fin m → α) (y : Fin n → α) :
    (fun i => f (Fin.addCases (motive := fun _ => α) x y i)) =
      Fin.addCases (motive := fun _ => β) (f ∘ x) (f ∘ y) := by
  funext i
  refine Fin.addCases (motive := fun i => f (Fin.addCases x y i) =
    Fin.addCases (f ∘ x) (f ∘ y) i) (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.addCases_left, Function.comp_apply]
  · simp only [Fin.addCases_right, Function.comp_apply]

/-- 有限行的逐点定义相等。符号宽度须给出整行规律，禁止枚举不受输入限制的长度。 -/
private def finExt (t : Expr) : MetaM Expr := do
  let some (ty,f,g) := t.eq? | failure
  let ty ← whnf ty
  unless ty.isForall && ty.bindingDomain!.isAppOf ``Fin do failure
  let some n ← getNatValue? ty.bindingDomain!.appArg! | failure
  if n > 64 then failure
  let family ← withLocalDeclD `i ty.bindingDomain! fun i => do
    mkForallFVars #[i] (← mkEq (mkApp f i) (mkApp g i))
  let mut vs := #[]
  for i in [:n] do
    let j ← indexLit n i
    let lhs := mkApp f j
    unless ← isDefEq lhs (mkApp g j) do failure
    vs := vs.push (← mkEqRefl lhs)
  mkFunExt (← casesFn family .zero vs)

def certificate (c : Ctx) (t : Expr) : MetaM (Option Expr) := do
  let t := c.key t
  let env ← getEnv
  if t.isAppOf ``Eq then
    if let some h ← probe do
        let a ← App.named ``map_addCases_l
        unify a.body t
        a.check
      then return some h
    if let some h ← probe (finExt t) then return some h
  for r in c.hints do
    unless r.t.isForall && nameOf r.t.getForallBody == nameOf t do continue
    if let some h ← probe do
        let a ← App.read r.e r.t
        unify a.body t
        c.fill a
        a.check
      then return some h
  for raw in certNames t do
    let n := if env.contains raw then raw else mkPrivateName env (privateToUserName raw)
    unless env.contains n do continue
    let some h ← probe do
      let a ← App.named n
      unify a.body t
      c.fill a
      a.check
      | continue
    trace[transfer.detail] "证书 {h}"
    return some h
  -- 闭合模式的 .code.erase 等投影可能遮住了原子公式。
  if nameOf t == deltaN then
    let body ← whnf t.appArg!
    let h := nameOf body
    if h == zfc ++ `Definitional.Formula.mem || h == zfc ++ `Definitional.Formula.atom then
      let a ← App.named (deltaN ++ Name.mkSimple h.getString!)
      unify a.body t
      return some (← a.check)
  if nameOf t == closedN then
    let h := nameOf t.appArg!
    let mut rule := none
    let mut u := t
    if h == (project ++ `Formula.subset) || h == (project ++ `Formula.extensionalEq) then
      let a ← App.named (h.appendAfter "_freeClosed_iff")
      let some (left,right) := a.body.iff? | return none
      unify left t
      u ← inst right
      rule := some (← a.check)
    else u ← whnf t
    if u.isAppOfArity ``And 2 then
      let some x ← c.proof? u.appFn!.appArg! | return none
      let some y ← c.proof? u.appArg! | return none
      let proof ← mkAppM ``And.intro #[x,y]
      if let some r := rule then return some (← mkAppM ``Iff.mpr #[r,proof])
      return some proof
    return ← c.proof? u
  return none

private def columnsProof (c : Ctx) (t : Expr) (n : Nat) : MetaM Expr := do
  let mut vs := #[]
  for i in [:n] do
    let a := norm (t.bindingBody!.instantiate1 (← indexLit n i))
    let some h ← c.proof? a
      | throwError "第 {i+1} 个参数缺少对应证据 {a}"
    vs := vs.push h
  casesFn t .zero vs

def discharge (app : App) (c : Ctx) : MetaM Expr := do
  for x in app.xs do
    if ← x.mvarId!.isAssigned then continue
    let t ← inst (← inferType x)
    if !t.hasExprMVar && (← isProp t) then
      if let some h ← c.proof? t then x.mvarId!.assign h
      else if t.isForall && t.bindingDomain!.isAppOf ``Fin then
        let some n ← getNatValue? t.bindingDomain!.appArg!
          | throwError "符号宽度下需要整行的对应证据 {t}"
        x.mvarId!.assign (← columnsProof c t n)
      else if let some h ← certificate c t then x.mvarId!.assign h
      else throwError "应用 {app.fn} 尚缺 {t}"
  app.check

def Link.finish (l : Link) (c : Ctx) (n : Expr) : MetaM Expr := do
  let v ← discharge l.app c
  trace[transfer] "传输 {l.app.fn}，反向 {l.rev}，槽位数 {n}"
  if l.rev then return ← mkAppM ``Iff.symm #[v]
  return v

/-- 反向经过子类型投影时，需要每个参数的实际归属证据。整行参数保留整行证明。 -/
private def liftSubtype (c : Ctx) (α pred : Expr) (v : Values) : MetaM Values := do
  let u ← getLevel α
  let pack := fun x h => mkApp4 (mkConst ``Subtype.mk [u]) α pred x h
  if let some row := v.row? then
    let bound := mkApp (mkConst ``Fin) v.width
    let x := norm (mkApp row (mkBVar 0))
    let ty := mkForall `i .default bound (pred.beta #[x])
    if let some h ← c.proof? ty then
      let r := mkLambda `i .default bound (pack x (mkApp h (mkBVar 0)))
      return {width := v.width,row? := some r}
  let mut xs := #[]
  for i in [:(← v.length)] do
    let x ← v.atIndex i
    if x.isAppOfArity ``Subtype.val 3 then
      if ← isDefEq x.appFn!.appArg! pred then
        xs := xs.push x.appArg!
        continue
    let a := pred.beta #[x]
    let some h ← c.proof? a | throwError "第 {i+1} 个槽缺少归属证明 {a}"
    xs := xs.push (pack x h)
  return {width := v.width,cells := xs}

private def pinImage (c : Ctx) (s : Sat) (r : Reading) : MetaM Unit := do
  let e ← inst s.env
  unless e.isAppOfArity envMapN 5 && e.hasExprMVar do return
  let a := e.getAppArgs
  let pick := a[2]!
  let base := a[4]!
  if !base.isMVar then return
  if pick.isAppOfArity ``Subtype.val 2 then
    let v ← liftSubtype c pick.appFn!.appArg! pick.appArg! r.values
    unify base (← v.toEnv a[0]! c)
    return
  let dom ← domOf a[0]!
  let mut xs := #[]
  for i in [:(← r.values.length)] do
    let x ← mkFreshExprMVar dom
    unify (mkApp pick x) (← r.values.atIndex i)
    let x ← inst x
    if x.hasExprMVar then throwError "第 {i+1} 槽没有已知原像"
    xs := xs.push x
  unify base (← (Values.mk (mkNatLit xs.size) xs none).toEnv a[0]! c)

/-- 先核对模型和相邻赋值，再求解证书。缺失列不会触发重新搜索其它列的排列。 -/
def extendLink (a b : Reading) (both : Bool) (ls : Array Link)
    (r : Scheme) (rev last : Bool) : MetaM (Array Link) := do
  let l ← Link.of r rev
  if both && !l.both then throwError "单向保持不能推出双向等价"
  if let some prev := ls.back? then
    unify prev.dst.model l.src.model
    unify prev.dst.env l.src.env
  else unify l.src.model a.sat.model
  if last then unify l.dst.model b.sat.model
  l.setup a.sat
  return ls.push l

private def linkPath (c : Ctx) (a b : Reading) (ls : Array Link) : MetaM Unit := do
  let s := ls[0]!.src
  let t := ls.back!.dst
  if s.env.isMVar then unify s.env (← a.values.toEnv a.sat.model c)
  if t.env.isMVar then unify t.env (← b.values.toEnv b.sat.model c)
  for l in ls do
    let mut rest := #[]
    for x in l.app.xs do
      if ← x.mvarId!.isAssigned then continue
      let ty ← inst (← inferType x)
      if ty.isForall && ty.bindingDomain!.isAppOf ``Fin then rest := rest.push x
    c.fill l.app rest
  pinImage c s a
  pinImage c t b

structure Goal where
  left : Expr
  right : Expr
  input? : Option Expr := none
  iff : Bool := true
  deriving Inhabited

/-- 让结果中的两个语义命题直接复用目标，而不重复存储逐槽求值的表达式。 -/
theorem read_iff_l {p q u v : Prop} (a : u ↔ p) (t : u ↔ v) (b : v ↔ q) : p ↔ q :=
  a.symm.trans (t.trans b)

theorem read_imp_l {p q u v : Prop} (a : u ↔ p) (t : u ↔ v) (b : v ↔ q) (h : p) : q :=
  b.mp (t.mp (a.mpr h))

def prove (c : Ctx) (goal : Goal) (a b : Reading) (ls : Array Link) : MetaM Expr := do
  linkPath c a b ls
  trace[transfer.detail] "左赋值 {← inst ls[0]!.src.env}，右赋值 {← inst ls.back!.dst.env}"
  let u ← a.finish c (← inst ls[0]!.src.env)
  let v ← b.finish c (← inst ls.back!.dst.env)
  let ps ← ls.mapM (·.finish c a.values.width)
  if ls.size == 1 && ls[0]!.both then
    let h := if goal.iff then ``read_iff_l else ``read_imp_l
    let lhs := (← inst a.app.body).appFn!.appArg!
    let rhs := (← inst b.app.body).appFn!.appArg!
    let e := mkApp7 (mkConst h) goal.left goal.right lhs rhs u ps[0]! v
    if let some x := goal.input? then return mkApp e x
    return e
  if goal.iff then
    let mut e ← mkAppM ``Iff.symm #[u]
    for h in ps do e ← mkAppM ``Iff.trans #[e,h]
    return ← mkAppM ``Iff.trans #[e,v]
  let run := fun h => do
    let mut w ← mkAppM ``Iff.mpr #[u,h]
    for l in ls, p in ps do
      w ← if l.both then mkAppM ``Iff.mp #[p,w] else pure (mkApp p w)
    mkAppM ``Iff.mp #[v,w]
  if let some h := goal.input? then return ← run h
  withLocalDeclD `h goal.left fun h => do
    mkLambdaFVars #[h] (← run h)

end YesMetaZFC.Tactic.Transfer
