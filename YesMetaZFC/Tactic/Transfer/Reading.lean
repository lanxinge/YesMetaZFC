import YesMetaZFC.Tactic.Transfer.Base

/-! # 由语义端反求对象语言公式与赋值
同一谓词可能既有普通读法也有有界读法。候选名只负责定位，参数和证书仍按类型核对。 -/
namespace YesMetaZFC.Tactic.Transfer
open Lean Meta

def fin (n : Nat) := mkApp (mkConst ``Fin) (mkNatLit n)

def indexLit (n i : Nat) : MetaM Expr := do
  if i >= n then throwError "索引 {i} 越界，行宽 {n}"
  let h := mkApp (mkConst ``Nat.instNeZeroSucc) (mkNatLit (n-1))
  return mkApp3 (mkConst ``Fin.ofNat) (mkNatLit n) h (mkNatLit i)

def boundLit (n i : Nat) : MetaM Expr := do
  return mkApp2 (mkConst (termN ++ `bound)) (mkNatLit n) (← indexLit n i)

/-- 证据也可依赖下标。每层只增加一个后继，不重复枚举整个前缀。 -/
def casesFn (ty : Expr) (level : Level) (vs : Array Expr) : MetaM Expr := do
  let n := vs.size
  let family := mkLambda `i .default (fin n) ty.bindingBody!
  withLetDecl `F (← inferType family) family fun F => do
    let mut motives := #[]
    let mut motive := F
    for j in [:n] do
      motives := motives.push motive
      let k := n-j-1
      let next := mkApp2 (mkConst ``Fin.succ) (mkNatLit k) (mkBVar 0)
      motive := mkLambda `i .default (fin k) (mkApp motive next)
    let mut row := mkLambda `i .default (fin 0) (mkApp2 (mkConst ``Fin.elim0 [level])
      (mkApp motive (mkBVar 0)) (mkBVar 0))
    for j in [:n] do
      row := mkApp4 (mkConst ``Fin.cases [level]) (mkNatLit j) motives[n-j-1]! vs[n-j-1]! row
    mkLetFVars #[F] row

def constRow (ty : Expr) (vs : Array Expr) : MetaM Expr := do
  if vs.isEmpty then throwError "空行需要已有赋值"
  let u ← getLevel ty
  if vs.size >= 3 then
    let values ← mkListLit ty vs.toList
    return mkApp2 (mkConst ``List.get [← decLevel u]) ty values
  let mut v := mkLambda `i .default (fin 1) vs.back!
  for j in [1:vs.size] do
    let motive := mkLambda `i .default (fin (j+1)) ty
    v := mkApp4 (mkConst ``Fin.cases [u]) (mkNatLit j) motive vs[vs.size-j-1]! v
  return v

structure Sat where
  model : Expr
  width : Expr
  env : Expr
  code : Expr
  deriving Inhabited

def sat? (p : Expr) : Option Sat := do
  let p := norm p
  guard (p.isAppOfArity satN 4)
  let a := p.getAppArgs
  return ⟨a[0]!,a[1]!,a[2]!,a[3]!⟩

def Sat.inst (s : Sat) : MetaM Sat := do
  return ⟨← Transfer.inst s.model,← Transfer.inst s.width,← Transfer.inst s.env,← Transfer.inst s.code⟩

def universeOf (m : Expr) : MetaM Level := do
  let t ← inst (← inferType m)
  let some u := t.getAppFn.constLevels!.head? | throwError "无法读取模型 {m} 的宇宙"
  instantiateLevelMVars u

def domOf (m : Expr) : MetaM Expr := do
  return mkApp (mkConst domainN [← universeOf m]) m

structure Values where
  width : Expr
  -- 从同一有限行读取的整列保留函数本身。
  cells : Array Expr := #[]
  row? : Option Expr := none
  deriving Inhabited

def Values.length (v : Values) : MetaM Nat := do
  let some n ← getNatValue? v.width | throwError "符号宽度下需要整行对应证据"
  return n

def Values.atIndex (v : Values) (i : Nat) : MetaM Expr := do
  if let some r := v.row? then return norm (mkApp r (← indexLit (← v.length) i))
  return v.cells[i]!

/-- 若输入就是依序枚举的 v 0, …, v (n-1)，保留 v，因而可直接吃整行映射证据。 -/
private def Values.sourceRow? (v : Values) : MetaM (Option Expr) := do
  let some h := v.cells[0]? | return none
  if !h.isApp then return none
  let r := h.appFn!
  if v.cells.any fun e => !e.isApp || e.appFn! != r then return none
  let ty ← inferType r
  unless ty.isForall && ty.bindingDomain!.isAppOf ``Fin do return none
  let n := v.cells.size
  unless ← isDefEqGuarded ty.bindingDomain! (fin n) do return none
  for i in [:n] do
    unless ← isDefEqGuarded v.cells[i]!.appArg! (← indexLit n i) do return none
  return some r

def Values.row (v : Values) (m : Expr) : MetaM Expr := do
  if let some r := v.row? then return r
  let d ← domOf m
  if v.cells.isEmpty then return mkApp (mkConst ``Fin.elim0 [← getLevel d]) d
  constRow d v.cells

def Values.toEnv (v : Values) (m : Expr) (c : Ctx) : MetaM Expr := do
  let r ← v.row m
  let defaultVal ← if let some x := v.cells[0]? then pure x
    else if let some n ← getNatValue? v.width then do
      if n > 0 then v.atIndex 0
      else if let some x ← c.find (← domOf m) then pure x
      else throwError "零元公式需要模型 {m} 的一个域元素"
    else if let some x ← c.find (← domOf m) then pure x
    else throwError "符号长度的赋值尚缺一个自由变量值" 
  let free := mkLambda `i .default (mkConst (zfc ++ `FreeVarId)) defaultVal
  return mkApp4 (mkConst (envN ++ `mk) [← universeOf m]) m v.width r free

structure Reading where
  app : App
  sat : Sat
  values : Values
  proposition : Expr
  deriving Inhabited

private structure Column where
  param : Expr
  value : Expr
  len? : Option Expr

private def columns (a : App) (s : Sat) : MetaM (Array Column) := do
  let dom ← domOf s.model
  let mut out := #[]
  for x in a.xs do
    if x == s.env || x == s.width then continue
    let t ← whnf (← inferType x)
    if t.isAppOf termN then
      out := out.push ⟨x,← mkFreshExprMVar dom,none⟩
    else if t.isForall && !t.bindingBody!.hasLooseBVars then
      let u ← whnf t.bindingBody!
      if u.isAppOf termN && t.bindingDomain!.isAppOf ``Fin then
        let v ← mkFreshExprMVar (← mkArrow t.bindingDomain! dom)
        out := out.push ⟨x,v,some t.bindingDomain!.appArg!⟩
  return out

private def replaceValues (cols : Array Column) (ρ t : Expr) : Expr :=
  t.replace fun e => do
    guard (e.isAppOfArity evalN 4 && e.appFn!.appArg! == ρ)
    let x := e.appArg!
    if let some c := cols.find? (·.param == x) then return c.value
    guard x.isApp
    let c ← cols.find? (·.param == x.appFn!)
    return mkApp c.value x.appArg!

private def template (name : Name) (p : Expr) :
    MetaM (App × Sat × Array Column) := do
  let a ← App.named name
  let some (lhs,rhs) := a.body.iff? | throwError "{name} 不是满足性读法"
  let some s := sat? lhs | throwError "{name} 左端不是 Project 满足关系"
  let cols ← columns a s
  let pat := replaceValues cols s.env rhs
  trace[transfer.detail] "{name} 的语义模板 {pat}，列数 {cols.size}"
  unify pat p
  return (a,s,cols)

/-- 语法端固定后，还没有赋值的另一端只在绑定下标已经确定时反解。重用、置换
都按真实列号检查。非绑定项的像仍要求环境或对应引理，不能把它当作新下标。 -/
private def fillOpen (c : Ctx) (sat : Sat) (cols : Array Column) : MetaM Unit := do
  let s ← sat.inst
  unless s.env.isMVar do return
  for h in c.hints do
    if h.t.isAppOf envN && (← isDefEqGuarded h.t (← inferType s.env)) then
      unify s.env h.e
      return
  let some n ← getNatValue? s.width | throwError "请用 using 提供符号长度的赋值"
  let mut cells : Array (Option Expr) := Array.replicate n none
  for col in cols do
    let arg ← whnf (← inst col.param)
    unless arg.isAppOfArity (termN ++ `bound) 2 do throwError "请提供项 {arg} 所在的赋值"
    let some i ← getNatValue? (← whnf (mkApp2 (mkConst ``Fin.val) s.width arg.appArg!))
      | throwError "无法定位下标 {arg}"
    if i >= n then throwError "绑定下标越界"
    let x ← inst col.value
    if let some y := cells[i]! then unify x y
    cells := cells.set! i (some x)
  unless cells.all Option.isSome do throwError "存在未定位的列，请用 using 提供整行赋值"
  let v : Values := {width := s.width, cells := cells.filterMap id}
  let v := {v with row? := ← v.sourceRow?}
  unify s.env (← v.toEnv s.model c)

/-- 一侧已有公式时直接复用其中的原始项。 -/
def openReading (c : Ctx) (name : Name) (p : Expr) : MetaM (App × MetaM Unit) := do
  let (a,s,cols) ← template name p
  c.fill a #[s.env]
  return (a,fillOpen c s cols)

/-- 保留一个长度可以含变量的尾行。其余标量依次放在最前面。
只为标量生成下标，不对 n 做计算、展开或分类讨论。 -/
private def withTail (s : Sat) (cols : Array Column) (tail : Column) (d : Expr) :
    MetaM Values := do
  let ty ← domOf (← inst s.model)
  let u ← getLevel ty
  let mut row ← inst tail.value
  let mut n := d
  let mut ix := mkBVar 0
  let mut cells := #[]
  for col in cols.reverse do
    if col.param == tail.param then continue
    if col.len?.isSome then throwError "仅支持一段符号长度的尾行"
    let x ← inst col.value
    let next := if let some k := n.rawNatLit? then mkNatLit (k+1) else mkApp (mkConst ``Nat.succ) n
    let motive := mkLambda `i .default (mkApp (mkConst ``Fin) next) ty
    row := mkApp4 (mkConst ``Fin.cases [u]) n motive x row
    ix := mkApp2 (mkConst ``Fin.succ) n ix
    n := next
    cells := cells.push x
  if row.hasExprMVar then throwError "尾行中的对象没有完全确定"
  let prev := if cells.isEmpty then d else if let some k := n.rawNatLit? then mkNatLit (k-1) else n.appArg!
  unify s.width n
  let bound := mkApp (mkConst (termN ++ `bound)) n
  let shape := mkLambda `i .default (mkApp (mkConst ``Fin) d) (mkApp bound ix)
  unify tail.param shape
  let mut k := 0
  for col in cols do
    if col.param == tail.param then continue
    let mut j := mkApp (mkConst ``Fin.ofNat) n
    j := mkApp2 j (mkApp (mkConst ``Nat.instNeZeroSucc) prev) (mkNatLit k)
    unify col.param (mkApp bound j)
    k := k+1
  return {width := n, cells := cells.reverse,row? := some row}

/-- 有些读法只在前提中提到载体或自然数对象。将实际求值替成槽变量，
从已知前提反求这几列。完整的证明仍在赋值固定后才填入。 -/
private def hiddenValues (c : Ctx) (a : App) (s : Sat) (cols : Array Column) : MetaM Unit := do
  unless ← cols.anyM fun x => return (← inst x.value).hasExprMVar do return
  for _ in [:2] do
    let mut moved := false
    for x in a.xs do
      if ← x.mvarId!.isAssigned then continue
      let t ← inst (← inferType x)
      let pat := replaceValues cols s.env t
      if pat == t || !pat.hasExprMVar then continue
      if (← c.find pat).isSome then moved := true
    unless moved do break

/-- 两侧都以命题书写时，按读法参数次序统一生成对象项。 -/
def read (c : Ctx) (name : Name) (p : Expr) : MetaM Reading := do
  let (a,s,cols) ← template name p
  hiddenValues c a s cols
  let tails := cols.filter (·.len?.isSome)
  if tails.size == 1 && cols.size > 1 then
    let some col := tails[0]? | failure
    let vals ← withTail s cols col (← inst col.len?.get!)
    c.fill a #[s.env]
    return ⟨a,← s.inst,vals,p⟩
  let mut ns := #[]
  let mut n := 0
  for col in cols do
    let len ← if let some d := col.len? then do
        let d ← inst d
        let some k ← getNatValue? d | do
          let vals ← withTail s cols col d
          c.fill a #[s.env]
          return ⟨a,← s.inst,vals,p⟩
        pure k
      else pure 1
    ns := ns.push len
    n := n+len
  unify s.width (mkNatLit n)
  let mut vals : Values := {width := mkNatLit n}
  let mut offset := 0
  for col in cols, len in ns do
    let v ← inst col.value
    if v.hasExprMVar then throwError "{name} 的槽 {offset} 未能由 {p} 确定"
    if col.len?.isNone then
      unify col.param (← boundLit n offset)
      vals := {vals with cells := vals.cells.push v}
    else if cols.size == 1 then
      unify col.param (mkApp (mkConst (termN ++ `bound)) (mkNatLit n))
      vals := {vals with row? := some v}
    else if len == 0 then
      let ty := mkApp (mkConst termN) (mkNatLit n)
      unify col.param (mkApp (mkConst ``Fin.elim0 [← getLevel ty]) ty)
    else
      let mut ts := #[]
      let mut cells := vals.cells
      for i in [:len] do
        ts := ts.push (← boundLit n (offset+i))
        cells := cells.push (norm (mkApp v (← indexLit len i)))
      let l ← constRow (← inferType ts[0]!) ts
      unify col.param l
      vals := {vals with cells}
    offset := offset+len
  if vals.row?.isNone then vals := {vals with row? := ← vals.sourceRow?}
  c.fill a #[s.env]
  let s ← s.inst
  if s.model.hasExprMVar || s.code.hasExprMVar then
    throwError "请提供 {name} 缺少的模型或编码参数"
  return ⟨a,s,vals,p⟩

/-- 有些目标已把外部像改写为固定名称。逐参数使用上下文给出的等式，避免全局重写。 -/
def Ctx.alignValues (c : Ctx) (got want h : Expr) : MetaM Expr := do
  if ← isDefEqGuarded got want then return h
  unless got.getAppFn == want.getAppFn && got.getAppNumArgs == want.getAppNumArgs do
    throwError "命题不一致，读法得到 {got}，目标为 {want}"
  let mut f := got.getAppFn
  let mut proof : Option Expr := none
  for l in got.getAppArgs, r in want.getAppArgs do
    if ← isDefEqGuarded l r then
      if let some p := proof then proof := some (← mkCongrFun p l)
    else
      let q ← if let some q ← c.find (← mkEq l r) then pure q
        else if let some q ← c.find (← mkEq r l) then mkEqSymm q
        else throwError "缺少像的等式 {l} = {r}"
      proof := some (← if let some p := proof then mkCongr p q else mkCongrArg f q)
    f := mkApp f l
  let some p := proof | throwError "两侧语义端未能对齐"
  mkAppM ``Iff.trans #[h,← mkAppM ``Eq.to_iff #[p]]

def Reading.finish (r : Reading) (c : Ctx) (ρ : Expr) : MetaM Expr := do
  unify r.sat.env ρ
  c.fill r.app
  let e ← r.app.check
  let some (_,q) := (← inst r.app.body).iff? | failure
  c.alignValues q r.proposition e

def stem (n : Name) : String :=
  let s := n.getString!
  let s := if s.endsWith "_d" then (s.dropEnd 2).toString else s
  s.decapitalize

def readingNames (c : Ctx) (p : Expr) : MetaM (Array Name) := do
  if !c.reads.isEmpty then return c.reads
  let env ← getEnv
  let n := nameOf (norm p)
  if !n.isStr then return #[]
  if n == (zfc ++ `Structure.MemberSubset) then return #[project ++ `Formula.satisfies_subset_iff]
  if n == (zfc ++ `Structure.mem) then return #[project ++ `Formula.satisfies_mem_iff]
  if n == ``Eq then return #[project ++ `Formula.satisfies_extensionalEq_iff_eq]
  let s := stem n
  let mut out := #[]
  let direct := match n with
    | `YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d => #[internal ++ `rt_tuple0_sat_l]
    | `YesMetaZFC.SetTheory.Structure.TransitiveSet => #[project ++ `Formula.satisfies_isTransitive_iff]
    | `YesMetaZFC.SetTheory.Structure.IsLimitOrdinal => #[zfc ++ `KP.limit0_sat_l]
    | `YesMetaZFC.SetTheory.Structure.IsOrdinal => #[zfc ++ `KP.ord0_sat_l]
    | `YesMetaZFC.SetTheory.Structure.SuccessorOf => #[zfc ++ `KP.succ0_sat_l]
    | `YesMetaZFC.SetTheory.Structure.IsOmega => #[inner ++ `omega0_sat_l]
    | `YesMetaZFC.SetTheory.Structure.PairMember => #[inner ++ `rd_entry0_sat_l]
    | `YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo => #[inner ++ `fn0_sat_l]
    | _ => #[]
  for r in direct do if env.contains r then out := out.push r
  if (n.getString!.startsWith "KPair") then
    let r := n.getPrefix ++ `kpair0_sat_l
    if env.contains r then out := out.push r
  for key in [n.getPrefix ++ Name.mkSimple (s ++ "0_sat_l"),
      n.getPrefix ++ Name.mkSimple (s ++ "_sat_l")] ++ getAliases env (n.appendAfter "_sp_rule") false do
    let key := if env.contains key then key else mkPrivateName env (privateToUserName key)
    if env.contains key && !out.contains key then out := out.push key
  return out

end YesMetaZFC.Tactic.Transfer
