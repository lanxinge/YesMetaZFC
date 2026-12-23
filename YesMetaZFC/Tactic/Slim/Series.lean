import YesMetaZFC.Tactic.Slim.Proof

/-! # 有界元数的传递合成

等式链中每条输入证据只写入一次。每个八元块消化七条新边和上一段的结论，
不足八条时使用四元块，末尾不足四条时使用普通传递性。
-/
open Lean Meta
namespace YesMetaZFC.Tactic.Slim.Proof

private theorem chain4_l {α : Sort u} {a b c d e : α}
    (p : a = b) (q : b = c) (r : c = d) (s : d = e) : a = e :=
  (p.trans q).trans (r.trans s)

private theorem chain8_l {α : Sort u} {a b c d e f g h i : α}
    (p : a = b) (q : b = c) (r : c = d) (s : d = e)
    (t : e = f) (v : f = g) (w : g = h) (z : h = i) : a = i :=
  (chain4_l p q r s).trans (chain4_l t v w z)

abbrev Steps := Array (Expr × Expr)

/-- 每一项是终点及从上一点到它的等式或等价证明。 -/
def Rel.join (r : Rel) (x : Expr) (xs : Steps) : Expr := Id.run do
  let some (y,q) := xs[0]? | return r.refl x
  let mut cur := y
  let mut pf := q
  let mut j := 1
  while j < xs.size do
    if let .eq u α := r then
      let rem := xs.size - j
      if rem >= 3 then
        let (f,k) := if rem >= 7 then (``chain8_l,7) else (``chain4_l,3)
        let mut block := mkApp3 (mkConst f [u]) α x cur
        for t in [j:j+k] do block := mkApp block xs[t]!.1
        block := mkApp block pf
        for t in [j:j+k] do block := mkApp block xs[t]!.2
        pf := block
        j := j+k
        cur := xs[j-1]!.1
        continue
    let (z,w) := xs[j]!
    pf := r.trans x cur z pf w
    cur := z
    j := j+1
  return pf

def chain (x : Expr) (xs : Steps) : MetaM Expr := do
  let some (_,h) := xs[0]? | throwError "等式链为空"
  if xs.size == 1 then return h
  let some (α,_,_) := (← inferType h).eq? | throwError "非等式证据"
  return (Rel.eq (← getLevel α) α).join x xs

end YesMetaZFC.Tactic.Slim.Proof
