import YesMetaZFCMathlib.Apply
import YesMetaZFC.SetTheory.Shallow.Witness
import YesMetaZFC.SetTheory.Shallow.Theory

/-! # 从所选模型构造闭句要求的全部见证
闭句的参数顺序已知。直接将相应证据传给局部战术所用的解释器，不再搜索局部上下文。
-/
namespace YesMetaZFC.Tactic.Shallow
open Lean Elab SetTheory SetTheory.Shallow SetTheory.InnerModel

def Plan.kp (p : Plan) (h : Term) : MacroM Term := do
  match p.strength with
  | .kp => pure h
  | .zf => `(ZF.modelsKP $h)
  | .zfc => `(ZF.modelsKP (ZFC.models_zf_l $h))
  | _ => Macro.throwError "当前背景不能直接提供 KP 证据"

def Plan.pairs (p : Plan) (h : Term) : MacroM Term := do
  if p.strength == .pair then
    `(kpair_interpretation_l _ ($h).1 (pair_exists_l $h))
  else `(kp_pair_l $(← p.kp h))

private def evidence (t : Term) : TermElabM Expr := do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasExprMVar || e.hasSorry then throwErrorAt t "尚缺证据"
  return e

/-- 由闭句编译器提供已定序的对象和证明，不信任生成器提供的证明类型。 -/
elab "shallowProof% " n:ident e:term:max "[" xs:term,* "]" "[" fs:term,* "]" "[" hs:term,* "]" : term => do
  let p ← inspectTheorem (← realizeGlobalConstNoOverloadWithInfo n)
  let values ← xs.getElems.mapM evidence
  let facts ← fs.getElems.mapM evidence
  let proofs ← hs.getElems.mapM evidence
  let mut offset := 0
  let mut rows := #[]
  for i in [:p.nodes.size] do
    let len := (p.conditions i).size
    rows := rows.push (facts.extract offset (offset+len))
    offset := offset+len
  unless offset == facts.size && p.globals.size == values.size && p.assumptions.size == proofs.size do
    throwError "证据列与 {p.source} 的参数不一致"
  let h ← evidence e
  let k ← if p.strength.level >= Basis.kp.level then do
      let t ← liftMacroM (p.kp e)
      pure (some (← evidence t))
    else pure none
  let t ← Meta.inferType h
  unless t.isAppOfArity ``Structure.Models 2 do throwErrorAt e "需要模型的理论证据"
  let m := t.appFn!.appArg!
  let interp ← if p.usesPair then do
    let t ← liftMacroM (p.pairs e)
    pure (some (← evidence t))
    else pure none
  let b ← p.interpret m values rows (some (mkProj ``And 0 h)) k (if p.strength == .zfc then some h else none)
    (if p.strength == .zf then some h else none) interp
  b.prove proofs

def factName (i j : Nat) : Ident := mkIdent (.mkSimple s!"h{i}_{j}")
def premiseName (i : Nat) : Ident := mkIdent (.mkSimple s!"hyp{i}")

def Plan.terms (p : Plan) : Array Term :=
  p.globals.map fun i => ⟨(p.id i).raw⟩

def Plan.guards (p : Plan) (i : Nat) : Array Ident :=
  (Array.range (p.conditions i).size).map (factName i)

private def witness (p : Plan) (i : Nat) (h : Term) : MacroM Term := do
  let n := p.nodes[i]!
  let k ← if p.strength.level <= Basis.pair.level then pure h else p.kp h
  let zf ← if p.strength == .zfc then `(ZFC.models_zf_l $h) else pure h
  let xs := n.deps.map p.id
  let fp (j : Nat) := factName n.deps[j]! 0
  let member (j : Nat) :=
    let x := n.deps[j]!
    if p.nodes[x]!.op == .input then fp j else mkIdent (.mkSimple s!"v{x}")
  let a := p.id (p.domain i)
  match n.op with
  | .join => `(join_l $k $(xs[0]!) $a)
  | .meet => `(meet_l $k $(xs[0]!) $a)
  | .seq => `(seq_l $k $(xs[0]!) $(xs[1]!) $a)
  | .reuse => if n.sort.usesPair then `(same_graph_l $(fp 0)) else `(same_set_l $(xs[0]!))
  | .empty => `(empty_exists_l $k)
  | .singleton =>
    if p.strength == .pair then `(singleton_exists_l $h $(xs[0]!))
    else `(KP.exists_singleton $k $(xs[0]!))
  | .inter => `(inter_exists_l $k $(xs[0]!) $(xs[1]!))
  | .union => `(KP.exists_unionOfTwo $k $(xs[0]!) $(xs[1]!))
  | .diff => `(diff_exists_l $k $(xs[0]!) $(xs[1]!))
  | .compl => `(diff_exists_l $k $a $(xs[0]!))
  | .image => `(image_exists_l $k $(fp 0) $(xs[1]!))
  | .preimage => `(preimage_exists_l $k $(fp 0) $(xs[1]!))
  | .power => `(ZF.exists_powerSet $zf $(xs[0]!))
  | .wholeFamily => `(ZF.exists_powerSet $zf $a)
  | .range => `(image_exists_l $k $(fp 0) $(p.id (p.domain n.deps[0]!)))
  | .identity => `(identity_exists_l $k $a)
  | .constant => `(constant_exists_l $k $a $(member 0))
  | .inverse => `(reverse_exists_l $k $(fp 0) $(factName n.deps[0]! 1) $(factName n.deps[0]! 2))
  | .comp => `(comp_exists_l $k $(fp 1) $(fp 0))
  | .value => `(value_exists_l $(fp 0) $(member 1))
  | .product => `(Binary_d.total_l $(fp 0) $(member 1) $(member 2))
  | _ => Macro.throwError "输入参数不是待构造的见证"

def Plan.modelProof (p : Plan) (n : Ident) (h : Term) (introduced := false) : MacroM Term := do
  let xs := p.terms
  let inputs := p.inputs.map p.id ++ p.inputs.flatMap p.guards ++ (p.premises false).map premiseName
  let fs := (Array.range p.nodes.size).flatMap p.guards
  let hs := (Array.range p.assumptions.size).map premiseName
  let mut script ← `(tactic| exact shallowProof% $n:ident ($h) [$xs,*] [$fs:ident,*] [$hs:ident,*])
  let later := (p.premises true).map premiseName
  if !later.isEmpty then
    script ← `(tactic| (
      intro $later:ident*
      $script:tactic))
  for i in p.witnesses.reverse do
    let x := p.id i
    let a := factName i 0
    let b := factName i 1
    let value ← witness p i h
    if (p.conditions i).size == 2 then
      script ← `(tactic| (
        obtain ⟨$x, $a, $b⟩ := $value
        refine ⟨$x, $a, $b, ?_⟩
        $script:tactic))
    else if p.nodes[i]!.op == .value || p.nodes[i]!.op == .product then
      let v := mkIdent (.mkSimple s!"v{i}")
      script ← `(tactic| (
        obtain ⟨$x, $v, $a⟩ := $value
        refine ⟨$x, $a, ?_⟩
        $script:tactic))
    else
      script ← `(tactic| (
        obtain ⟨$x, $a⟩ := $value
        refine ⟨$x, $a, ?_⟩
        $script:tactic))
  if introduced then return ← `(by $script:tactic)
  `(by
    intro $inputs:ident*
    $script:tactic)

end YesMetaZFC.Tactic.Shallow
