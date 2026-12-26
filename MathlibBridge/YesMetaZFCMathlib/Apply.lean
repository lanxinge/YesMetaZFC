import YesMetaZFC.Tactic.Shallow.Meaning
import YesMetaZFC.Tactic.Shallow.Statement
import YesMetaZFCMathlib.Inspect

/-! # 把数学定理直接作用于解释后的参数
先从局部对象构造原生解释，每个坐标一次。证明参数沿等价的正向送入原定理，结论沿逆向读回。
-/
namespace YesMetaZFC.Tactic.Shallow
open Lean Meta SetTheory SetTheory.Shallow

structure Native where
  plan : Plan
  values : Row
  reads : Row
  ext : Option Expr
  kp : Option Expr
  zfc : Option Expr
  zf : Option Expr
  interp : Option Expr
  objects : Row
  bounded : Bool
  earlier : Row

/-- 对于每个原生对象，读法的最后一个指标就是该对象。 -/
def Plan.interpret (p : Plan) (model : Expr) (objects : Array Expr)
    (facts : Array (Array Expr)) (ext kp : Option Expr) (zfc zf interp : Option Expr := none) : MetaM Native := do
  let mType ← whnf (← inferType model)
  let .const _ [u] := mType.getAppFn | throwError "无法读出模型的宇宙层 {mType}"
  -- 每一份原生载体可以位于不同的类型宇宙，但解释仍指向同一个模型。
  let atLevels (name : Name) (indices : List Nat) (args : Array Expr) := do
    let levels := indices.map fun i => Level.ofNat (p.lifts.getD i 0)
    mkAppM' (mkConst name (u :: levels)) args
  let mut vs : Row := {}
  let mut rs : Row := {}
  let objects : Row := Std.HashMap.ofList (p.globals.zip objects).toList
  if p.direct then
    for n in p.nodes, i in [:p.nodes.size] do
      if n.sort == .carrier then vs := vs.insert i (← mkAppM ``Structure.Domain #[model])
  for i in p.globals do
    let n := p.nodes[i]!
    let d := n.deps.map fun j => rs[j]!
    let h := facts[i]!
    let a := p.domain i
    let b := p.codomain i
    let family := match n.sort with | .family _ => true | _ => false
    if p.direct then
      let r ← match n.op with
        | .input =>
          match n.sort with
          | .set _ => mkAppM ``Members.read_l #[objects[i]!]
          | _ => pure objects[i]!
        | .reuse => mkAppM ``Members.same_l (d ++ h)
        | .empty => mkAppM ``Members.empty_l h
        | .singleton => mkAppM ``Members.singleton_l h
        | .inter => mkAppM ``Members.inter_l (d ++ h)
        | .union => mkAppM ``Members.union_l (d ++ h)
        | .diff => mkAppM ``Members.diff_l (d ++ h)
        | _ => throwError "模型域读法遇到有界运算"
      rs := rs.insert i r
      if let .point _ := n.sort then vs := vs.insert i r
      else vs := vs.insert i (← inferType r).appArg!
      continue
    let r ← match n.op with
      | .input =>
        match n.sort with
        | .collection _ none => atLevels ``sets_l [a] h
        | .collection _ (some _) => atLevels ``graphs_l [a,b] h
        | .query _ mode => atLevels (if mode == some true then ``testsAll else ``accepts) [a] #[objects[a]!,objects[i]!]
        | .carrier => atLevels ``Point [i] #[objects[i]!]
        | .algebra .. => pure h[0]!
        | .pre _ => atLevels ``pre_rel_l [a,a] h
        | .part _ => atLevels ``part_rel_l [a,a] h
        | .le _ | .rel .. => atLevels ``relation_l [a,b] h
        | .point _ => atLevels ``at_l [a] h
        | .family _ => throwError "任意集合族缺少表示证据"
        | .set _ => atLevels ``elements_l [a] h
        | .map .. | .emb .. | .equiv .. | .orderMap .. => atLevels ``map_l [a,b] #[h[0]!]
      | .join => mkAppM ``Collection.join_l (d ++ h)
      | .meet => mkAppM ``Collection.meet_l (d ++ h)
      | .seq => mkAppM ``Collection.seq_l (d ++ h)
      | .reuse => if n.sort.usesPair then mkAppM ``Maps.same_l (d.push h[1]!) else mkAppM ``Reads.same_l (d ++ h)
      | .empty => atLevels (if family then ``empty_family_l else ``empty_l) [a] #[objects[a]!,h[0]!]
      | .power => mkAppM ``power_l (d ++ h)
      | .wholeFamily => atLevels ``whole_l [a] #[objects[a]!,h[0]!]
      | .univ => atLevels ``univ_l [a] #[objects[a]!]
      | .singleton => do
        if !family then mkAppM ``singleton_l (d ++ h)
        else
          let some e := ext | throwError "空集的单元素族需要外延性"
          mkAppM ``singleton_empty_l (#[e] ++ d ++ h)
      | .value => mkAppM ``Maps.at_l (d ++ h)
      | .product => mkAppM ``binary_at_l (d ++ h)
      | .identity => atLevels ``identity_l [a] h
      | .constant => atLevels ``constant_l [a,b] (d ++ h)
      | .inverse => atLevels ``inverse_l [b,a] (facts[n.deps[0]!]!.take 3 ++ h)
      | .comp => mkAppM ``Maps.comp_l (d ++ h)
      | .inter => do
        if !family then mkAppM ``Reads.inter_l (d ++ h)
        else
          let some k := kp | throwError "集合族的交读法还需要模型能够构造两个上界的交集"
          mkAppM ``Family.inter_l (#[k] ++ d ++ h)
      | .union => mkAppM (if family then ``Family.union_l else ``Reads.union_l) (d ++ h)
      | .diff => mkAppM ``Reads.diff_l (d ++ h)
      | .compl => mkAppM ``Reads.compl_l (d ++ h)
      | .image => mkAppM ``Reads.image_l (d ++ h)
      | .preimage => mkAppM ``Reads.preimage_l (d ++ h)
      | .range => mkAppM ``Reads.range_l (d ++ h)
      | .bound | .dependent | .boundProduct => throwError "绑定项越出原量词"
    rs := rs.insert i r
    let v ← match n.sort with
      | .carrier | .query .. => pure r
      | .algebra _ laws => atLevels laws.build [a] (h ++ n.deps.map (fun j => facts[j]![0]!))
      | .emb .. => atLevels ``embedding [a,b] h
      | .equiv .. => atLevels ``equivalence [a,b] h
      | .le _ => do mkAppM ``leInst #[(← inferType r).appArg!]
      | .orderMap _ _ .embedding => mkAppM ``ordEmbedding (h ++ d)
      | .orderMap _ _ .iso => mkAppM ``ordIso (h ++ d)
      | .orderMap _ _ .hom =>
        let orders := n.deps.map fun j =>
          let ord := facts[j]![0]!
          if let .part _ := p.nodes[j]!.sort then mkProj ``And 0 ord else ord
        atLevels ``orderHom [a,b] (h ++ orders)
      | .pre _ => atLevels ``preOrder [a] h
      | .part _ => atLevels ``partOrder [a] h
      | _ => do pure (← inferType r).appArg!
    vs := vs.insert i v
  let zf ← match zfc with
    | some z => pure (some (← mkAppM ``ZFC.models_zf_l #[z]))
    | none => pure zf
  let interp ← match interp, kp with
    | none, some k => if p.usesPair then pure (some (← mkAppM ``InnerModel.kp_pair_l #[k])) else pure none
    | _, _ => pure interp
  return ⟨p,vs,rs,ext,kp,zfc,zf,interp,objects,false,{}⟩

def Native.family (b : Native) (i : Nat) := match b.plan.nodes[i]!.sort with
  | .family _ => true
  | _ => false

/-- 带入模型中的实际参数，用精化器核对构造脚本。 -/
def checkScript (script : Term) (goal : Expr) (vars : List (Name × Expr)) : MetaM Expr := do
  let rec bind : List (Name × Expr) → MetaM Expr
    | [] => Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
      let r ← Elab.Term.elabTermEnsuringType script goal
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let r ← instantiateMVars r
      if r.hasSorry || r.hasExprMVar then throwError "内部构造仍有未解义务"
      return r
    | (n,v) :: vs => do
      withLetDecl n (← inferType v) v fun x => do mkLetFVars #[x] (← bind vs)
  bind vars

/-- 直接把同一个对象公式交给分离战术，不接收外部的“任意关系均有编码”假设。 -/
private def Native.represent (b : Native) (w i : Nat) (j : Option Nat) (body : Claim) (goal : Expr) : MetaM Expr := do
  if let .edge r x y := body then
    if i == x && j == some y then return ← mkAppM ``existing_l #[b.reads[r]!]
  -- 在 x ∈ A 的守卫内，用 x ∈ A 实例化该处的真值测试。
  let p := if j.isSome then b.plan else
    {b.plan with nodes := b.plan.nodes.modify w fun n => {n with op := .univ}}
  let delta := b.zf.isNone
  let some law := b.zf <|> b.kp | throwError "逐点分离需要模型的 KP 或 ZF 证据"
  let q := p.under i j (p.statement body true) true
  let formula ← Elab.liftMacroM (q.syntaxFor p (if delta then .delta else .schema))
  let x := p.id i
  let a := p.id (p.domain i)
  let iz := mkIdent `srPair
  let hz := mkIdent `srZF
  let script ← if let some k := j then do
      let y := p.id k
      let c := p.id (p.domain k)
      if delta then
        `(by
          obtain ⟨D,hD⟩ := KP.kprod_exists_l $hz $a $c
          obtainₛ R, hR := ⟪p ∈ D | ∃ $x:ident ∈ $a:ident, ∃ $y:ident ∈ $c:ident,
            kpair0_sat_l(p,$x:ident,$y:ident) ∧ $formula⟫ via₀ $hz
          exact restrict0_l $hz hD hR)
      else `(by
        obtainₛ W, hW := ⟪$a:ident ∪ $c:ident⟫
        letₛ R := ⟪$x:ident, $y:ident ∈ W | $x:ident ∈ $a:ident ∧ $y:ident ∈ $c:ident ∧ $formula⟫ using $iz with hR, spec
        exact restrict_l hW hR spec)
    else if delta then
      `(by
        obtainₛ S, hS := ⟪$x:ident ∈ $a:ident | $formula⟫ via₀ $hz
        exact ⟨S,hS⟩)
    else if b.interp.isSome then
      `(by
        obtainₛ S, hS := ⟪$x:ident ∈ $a:ident | $formula⟫ using $iz
        exact ⟨S,hS⟩)
    else
      `(by
        obtainₛ S, hS := ⟪$x:ident ∈ $a:ident | $formula⟫ via $hz
        exact ⟨S,hS⟩)
  let mut vars := [(hz.getId,law)]
  if let some v := b.interp then vars := (iz.getId,v) :: vars
  for (k,v) in b.objects.toList do
    if p.reference k == k then vars := ((p.id k).getId,v) :: vars
  checkScript script goal vars

/-- 一次打开一个或两个点。所有依赖它们的值留在相应的量词内。 -/
private def Native.points (b : Native) (ids : List Nat) (k : Native → MetaM Expr) : MetaM Expr := do
  let dom ← mkAppM ``Structure.Domain #[b.values[b.plan.domain ids.head!]!.appFn!.appArg!]
  let rec loop (b : Native) : List Nat → MetaM Expr
    | i :: is => do
      let a := b.values[b.plan.domain i]!
      let sort := b.plan.nodes[i]!.sort
      let ty ← match sort with
        | .map _ j => mkArrow a b.values[j]!
        | .set _ => mkAppM ``Set #[a]
        | _ => pure a
      withLocalDeclD `p ty fun pt =>
      withLocalDeclD `x dom fun x => do
        let test ← match sort with
          | .map .. => mkAppM ``Maps #[b.interp.get!,x,pt]
          | .set _ => mkAppM ``Reads #[x,pt]
          | _ => mkAppM ``AtPoint #[x,pt]
        withLocalDeclD `h test fun h => do
          let q ← loop {b with reads := b.reads.insert i h, objects := b.objects.insert i x} is
          mkLambdaFVars #[pt,x,h] q
    | [] => do
        let rec chain (r o : Row) : List Nat → MetaM Expr
          | [] => k {b with reads := r, objects := o}
          | j :: js => do
            let d := b.plan.nodes[j]!.deps
            let fn := r[d[0]!]!
            let arg := r[d[1]!]!
            let fnTy := (← inferType fn).getAppArgs
            let argTy ← inferType arg
            let two := b.plan.nodes[j]!.op == .boundProduct
            withLocalDeclD `y dom fun y => do
              let (e,args) ← if two then do
                let rhs := r[d[2]!]!
                let z := (← inferType rhs).appFn!.appArg!
                let e ← mkAppM ``Eval₂_d #[fnTy[2]!,fnTy[3]!,argTy.appFn!.appArg!,z,y]
                pure (e,#[fn,arg,rhs])
              else do
                let e ← mkAppM ``Structure.PairMember
                  #[fnTy[fnTy.size-3]!, argTy.appFn!.appArg!, y, fnTy[fnTy.size-2]!]
                pure (e,#[fn,arg])
              withLocalDeclD `edge e fun xy => do
                let v ← mkAppM (if two then ``binary_at_l else ``Maps.at_l) (args.push xy)
                let inner ← chain (r.insert j v) (o.insert j y) js
                mkAppM (if two then ``binary_value_l else if b.bounded then ``Maps.bounded_value_l else ``Maps.value_l) (args.push (← mkLambdaFVars #[y,xy] inner))
        chain b.reads b.objects (ids.flatMap fun i => (b.plan.boundValues i).toList)
  loop b ids

private def Native.collection (b : Native) (i : Nat) := match b.plan.nodes[i]!.sort with
  | .collection .. => true
  | _ => false

partial def Native.read (b : Native) : Claim → MetaM Expr
  | .bit _ s => mkAppM ``Iff.refl #[b.reads[s]!]
  | .within all i h body => do
    let r ← b.points [i] fun s => s.read body
    mkAppM (if all then ``Collection.all_l else ``Collection.some_l) #[b.reads[h]!,r]
  | .mem x s => do
    if b.collection s then
      let some e := b.ext | throwError "族成员的读法需要外延性"
      return ← mkAppM ``Collection.mem_l #[b.reads[s]!,b.reads[x]!,e]
    mkAppM (if b.plan.direct then ``Members.mem else if b.family s then ``Family.mem else ``Reads.mem_l) #[b.reads[s]!, b.reads[x]!]
  | .sub s t => do
    if b.collection s then
      let some e := b.ext | throwError "族包含关系需要外延性"
      return ← mkAppM ``Collection.subset_l #[b.reads[s]!,b.reads[t]!,e]
    mkAppM (if b.plan.direct then ``Members.subset_l else if b.family s then ``Family.subset_l else ``Reads.subset_l) #[b.reads[s]!, b.reads[t]!]
  | .disj s t => do
    if b.collection s then
      let some e := b.ext | throwError "比较族成员需要外延性"
      return ← mkAppM ``Collection.disjoint_l #[b.reads[s]!,b.reads[t]!,e]
    if b.plan.direct then mkAppM ``Members.disjoint_l #[b.reads[s]!,b.reads[t]!]
    else if !b.family s then mkAppM ``Reads.disjoint_l #[b.reads[s]!,b.reads[t]!]
    else
      let some k := b.kp | throwError "集合族的不交读法需要内部空集"
      mkAppM ``Family.disjoint_l #[k,b.reads[s]!,b.reads[t]!]
  | .eq x y => do
    let args := #[b.reads[x]!, b.reads[y]!]
    if let .point _ := b.plan.nodes[x]!.sort then
      if b.plan.direct then return ← mkAppM ``Iff.refl #[← mkEq args[0]! args[1]!]
      return ← mkAppM ``AtPoint.eq_l args
    let some h := b.ext | throwError "从集合成员相同读回对象相等需要当前模型的外延性"
    let name := match b.plan.nodes[x]!.sort with
      | .map .. | .emb .. | .equiv .. | .orderMap .. => ``Maps.eq_l
      | .collection .. => ``Collection.eq_l
      | .family _ => ``Family.eq_l
      | _ => if b.plan.direct then ``Members.eq_l else ``Reads.eq_l
    mkAppM name (args.push h)
  | .nonempty s => mkAppM (if b.plan.direct then ``Members.nonempty_l else if b.collection s then ``Collection.nonempty_l else if b.family s then ``Family.nonempty_l else ``Reads.nonempty_l) #[b.reads[s]!]
  | .inhabited a => mkAppM' (mkConst ``carrier_nonempty_l b.values[a]!.getAppFn.constLevels!) #[b.values[a]!.appArg!]
  | .edge r x y => mkAppM ``Relates.edge_l #[b.reads[r]!,b.reads[x]!,b.reads[y]!]
  | .selected _ _ rule choice _ ids => do
    let some k := if choice then b.zfc else b.kp |
      throwError "内化见证需要当前模型满足 {if choice then "ZFC" else "KP"}"
    mkAppM rule (#[k] ++ ids.map (fun i => b.reads[i]!))
  | .inj f => mkAppM ``Maps.inj_l #[b.reads[f]!]
  | .surj f => mkAppM ``Maps.surj_l #[b.reads[f]!]
  | .neg p => do mkAppM ``not_congr #[← b.read p]
  | .conj p q => do mkAppM ``and_congr #[← b.read p, ← b.read q]
  | .disjunction p q => do mkAppM ``or_congr #[← b.read p, ← b.read q]
  | .imp p q => do mkAppM ``imp_congr #[← b.read p, ← b.read q]
  | .iff p q => do mkAppM ``iff_congr #[← b.read p, ← b.read q]
  | .propEq p q => do mkAppM ``prop_eq_l #[← b.read p, ← b.read q]
  | .packed n ids body => do
    let h ← b.read body
    let ty := (← inferType h).appArg!
    let args := ids.map fun i => some b.values[i]!
    let record ← mkAppOptM n args
    let ctor := getStructureCtor (← getEnv) n
    let pack ← withLocalDeclD `field ty fun v => do
      mkLambdaFVars #[v] (← mkAppOptM ctor.name (args.push (some v)))
    let unpack ← withLocalDeclD `obj record fun v => mkLambdaFVars #[v] (mkProj n 0 v)
    mkAppM ``Iff.trans #[h,← mkAppM ``Iff.intro #[pack,unpack]]

  | .quant all i body => do
    let ty := b.values[b.plan.domain i]!
    if b.plan.direct then
      return ← withLocalDeclD `x ty fun x => do
        let q ← Native.read {b with reads := b.reads.insert i x} body
        mkAppM (if all then ``forall_congr' else ``exists_congr) #[← mkLambdaFVars #[x] q]
    let r ← b.points [i] fun s => s.read body
    mkAppM (if all then ``forall_point_l else ``exists_point_l) #[r]
  | .query all _ p s f => do
    let t := b.objects[p]!
    let some i := f | return ← mkAppM (if all then ``all_subset_l else ``some_subset_l) #[t,b.reads[s.get!]!]
    let some k := b.kp | throwError "内部原像构造需要 KP"
    let args := #[k,t,b.reads[i]!]
    if let some j := s then mkAppM (if all then ``all_image_l else ``some_image_l) (args.push b.reads[j]!)
    else mkAppM (if all then ``all_range_l else ``some_range_l) args
  | .post rule ids body => do
    let vs ← ids.mapM fun i => do pure (← inferType b.reads[i]!).appArg!
    mkAppM ``Iff.trans #[← b.read body,← mkAppM rule vs]
  | .fiber w i j method body => do
    let openBody (c : Native) := Native.points {c with bounded := true} (i :: j.toList) fun s => s.read body
    let r ← if j.isSome then openBody b else
      withLocalDeclD `truth (mkSort .zero) fun t => do
        mkLambdaFVars #[t] (← openBody {b with reads := b.reads.insert w t})
    let h ← if j.isNone then mkAppM (if method == .predicate then ``pred_separate_l else ``separate_iff_l) #[r] else do
      let some v := b.interp | throwError "缺少有序对解释"
      match method with
      | .graph => mkAppM ``graph_iff_l #[v,r]
      | .output | .input =>
        let u ← mkAppM (if method == .output then ``output_l else ``input_l) #[r]
        mkAppM ``single_l #[v,r,u]
      | .descend g f =>
        let some k := b.kp | throwError "按默认值延拓需要 KP"
        let u ← mkAppM ``descend_one_l #[(← inferType b.reads[g]!).appArg!,(← inferType b.reads[f]!).appArg!]
        mkAppM ``prefer_iff_l #[k,r,u]
      | .unique k => mkAppM ``single_l #[v,r,← mkAppM ``unique_l #[b.earlier[k]!]]
      | _ =>
        let some z := b.zfc | throwError "逐点选择需要模型中的选择公理"
        mkAppM ``arbitrary_l #[v,z,r]
    let e ← b.represent w i j body (← inferType h).bindingDomain!
    return mkApp h e

def Native.prove (b : Native) (hs : Array Expr) : MetaM Expr := do
  let mut args := #[]
  let mut b := b
  let mut j := 0
  for a in b.plan.args do
    match a with
    | .data i => args := args.push (some b.values[i]!)
    | .pred i => args := args.push (some (← mkAppM ``asPredicate #[b.values[i]!]))
    | .bundle d _ => args := args.push (some (← mkAppM ``fiber #[b.values[d]!]))
    | .onFiber d r => args := args.push (some (← mkAppM ``onFiber #[b.values[d]!,b.values[r]!]))
    | .proof p ids =>
      let mut h ← mkAppM ``Iff.mp #[← b.read p, hs[j]!]
      if !ids.isEmpty then
        let mut t := (← inferType (← mkAppOptM b.plan.source args)).bindingDomain!
        let mut ctors := #[]
        for i in ids do
          t ← whnf t
          unless t.isAppOfArity ``Exists 2 do throwError "存在前提的层数不符"
          let mut x := b.values[i]!
          if let .set _ := b.plan.nodes[i]!.sort then
            if t.appFn!.appArg!.isForall then x ← mkAppM ``asPredicate #[x]
          let ctor := mkApp3 (mkConst ``Exists.intro t.getAppFn.constLevels!) t.appFn!.appArg! t.appArg! x
          ctors := ctors.push ctor
          t := (mkApp t.appArg! x).headBeta
        unless ← isDefEq t (← inferType h) do throwError "存在前提的见证与读法不符"
        h := ctors.foldr mkApp h
      b := {b with earlier := b.earlier.insert args.size h}
      args := args.push (some h)
      j := j + 1
  let source ← mkAppOptM b.plan.source args
  let mut result := source
  if !b.plan.explicitIds.isEmpty then
    let .thmInfo info ← getConstInfo b.plan.source | throwError "需要可检查的原证明"
    result := mkAppN (info.value.instantiateLevelParams info.levelParams source.getAppFn.constLevels!) source.getAppArgs
    for _ in b.plan.explicitIds do
      let some (_,subproof) ← introParts? result | throwError "实例化后无法核对存在见证"
      result := subproof
  let r ← mkAppM ``Iff.mpr #[← b.read b.plan.goal, result]
  let r ← instantiateMVars r
  if r.hasExprMVar then throwError "反射 {b.plan.source} 后仍有未确定的参数"
  return r

end YesMetaZFC.Tactic.Shallow
