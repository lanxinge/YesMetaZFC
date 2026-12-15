import YesMetaZFC.Tactic.Witness.Let

/-!
# 模型内部的见证构造

`letₛ` 组合局部构造并自动命名性质，`obtainₛ` 同时列出对象和证据名。
```lean
letₛ R := ⟪(𝒫(X) as P) × P⟫ using I
obtainₛ D, hD := ⟪x ∈ X | x ∈ B⟫
obtainₛ D, hD := ⟪x ∈ 𝒫(X) | ∀ a ∈ x, a ∈ B⟫
obtainₛ R, hR, edge := ⟪x,y ∈ X | x ∈ y⟫ using I
obtainₛ F, hF, edge := ⟪x ∈ X ↦ y ∈ Y | P(x,y)⟫ using I
obtainₛ A, hA := ⟪x ∈ X ↦ y | P(x,y)⟫
obtainₛ S, hS := ⟪∀ x ∈ X, ∃ y ∈ S, P(x,y)⟫
obtainₛ S, hS, F, hF, edge := ⟪x ∈ X ↦ y | P(x,y)⟫ using I
```
集合名由局部作用域解析，复合对象写作 `⌜e x⌝ₛ`。谓词使用已登记的模型读法，
或由形如 `∀ x y, φ.denote ρ x y ↔ P x y` 的局部等价式提供完整条件。
有序对记号省略方括号时沿用 FlatPairing，`[_]` 允许从关系证据推断解释。
函数图与像集只留下尚未给出的 `total`、`unique`、`bound` 中适用的目标。
有界图使用 `obtainₛ (point)` 时，把总性、唯一性和界合为逐点目标 `value`。
`obtainₛ (via [h])` 尝试从指定的局部读法填入侧条件。
`via` 指定分离证据，`via₀` 要求有界性证书。`set_option trace.witness true` 显示选取的依据。
-/

namespace YesMetaZFC.SetTheory.Witness
open Lean Meta Elab Tactic Surface

syntax "obtainₛ " ident ", " ident " := " "⟪" ident " ∈ " term:51 " | " setFormula "⟫"
  (&" via " term)? (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident " := " "⟪" ident " ∈ " term:51 " | " setFormula "⟫"
  &" via₀ " term (" using " term)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$x:ident ∈ $X:term | $p:setFormula⟫ $[via $v:term]? $[using $I:term]?) =>
  runSep D h x X p v I
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$x:ident ∈ $X:term | $p:setFormula⟫ via₀ $v:term $[using $I:term]?) =>
  runSep D h x X p (some v) I true

syntax "obtainₛ " "(" &"point" (" [" term,* "]")? (&" via " "[" term,* "]")? ")" ident ", " ident ", " ident " := "
  "⟪" ident " ∈ " term:51 " ↦ " ident " ∈ " term:51 " | "
  setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " "(" &"via" "[" term,* "]" ")" ident ", " ident ", " ident " := "
  "⟪" ident " ∈ " term:51 " ↦ " ident " ∈ " term:51 " | "
  setFormula "⟫" (" using " term)? : tactic

syntax "obtainₛ " "(" &"via" "[" term,* "]" ")" ident ", " ident " := "
  "⟪" ident " ∈ " term:51 " ↦ " ident " | " setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " "(" &"via" "[" term,* "]" ")" ident ", " ident ", " ident ", " ident ", " ident " := "
  "⟪" ident " ∈ " term:51 " ↦ " ident " | " setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " "(" &"via" "[" term,* "]" ")" ident ", " ident " := "
  "⟪" "∀ " ident " ∈ " term:51 ", " "∃ " ident " ∈ " ident ", " setFormula "⟫" (" using " term)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ (via [$vs:term,*]) $D:ident, $h:ident :=
    ⟪$x:ident ∈ $X:term ↦ $y:ident | $p:setFormula⟫ $[using $I:term]?) =>
  withEvidence (runImage D h x y X p I) false (some vs.getElems)
| `(tactic| obtainₛ (via [$vs:term,*]) $D:ident, $d:ident, $F:ident, $f:ident, $h:ident :=
    ⟪$x:ident ∈ $X:term ↦ $y:ident | $p:setFormula⟫ $[using $I:term]?) =>
  withEvidence (runGraph F f h x y X none p I (some (D,d))) false (some vs.getElems)
| `(tactic| obtainₛ (via [$vs:term,*]) $D:ident, $h:ident :=
    ⟪∀ $x:ident ∈ $X:term, ∃ $y:ident ∈ $B:ident, $p:setFormula⟫ $[using $I:term]?) => do
  unless B.getId == D.getId do throwErrorAt B "收集见证应落在 {D} 中"
  withEvidence (runImage D h x y X p I true) false (some vs.getElems)
| `(tactic| obtainₛ (point $[[$ts:term,*]]? $[via [$vs:term,*]]?) $F:ident, $f:ident, $h:ident :=
    ⟪$x:ident ∈ $X:term ↦ $y:ident ∈ $Y:term | $p:setFormula⟫ $[using $I:term]?) =>
  withEvidence (runGraph F f h x y X (some Y.raw) p I) true (vs.map (·.getElems)) (ts.map (·.getElems) |>.getD #[])
| `(tactic| obtainₛ (via [$vs:term,*]) $F:ident, $f:ident, $h:ident :=
    ⟪$x:ident ∈ $X:term ↦ $y:ident ∈ $Y:term | $p:setFormula⟫ $[using $I:term]?) =>
  withEvidence (runGraph F f h x y X (some Y.raw) p I) false (some vs.getElems)

syntax "obtainₛ " ident ", " ident " := " "⟪" ident " ∈ " term:51 " ↦ " ident " | "
  setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident ", " ident " := " "⟪" ident " ∈ " term:51
  " ↦ " ident " ∈ " term:51 " | " setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident ", " ident " := " "⟪" ident ", " ident " ∈ " term:51
  " | " setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident ", " ident ", " ident ", " ident " := "
  "⟪" ident " ∈ " term:51 " ↦ " ident " | " setFormula "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident " := " "⟪" "∀ " ident " ∈ " term:51 ", "
  "∃ " ident " ∈ " ident ", " setFormula "⟫" (" using " term)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪∀ $x:ident ∈ $X:term, ∃ $y:ident ∈ $B:ident, $p:setFormula⟫ $[using $I:term]?) => do
  unless B.getId == D.getId do throwErrorAt B "收集见证应落在 {D} 中"
  runImage D h x y X p I true
| `(tactic| obtainₛ $S:ident, $s:ident, $F:ident, $f:ident, $h:ident :=
    ⟪$x:ident ∈ $X:term ↦ $y:ident | $p:setFormula⟫ $[using $I:term]?) =>
  runGraph F f h x y X none p I (some (S,s))
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$x:ident ∈ $X:term ↦ $y:ident | $p:setFormula⟫ $[using $I:term]?) =>
  runImage D h x y X p I
| `(tactic| obtainₛ $F:ident, $f:ident, $h:ident := ⟪$x:ident ∈ $X:term ↦ $y:ident ∈ $Y:term | $p:setFormula⟫ $[using $I:term]?) =>
  runGraph F f h x y X (some Y.raw) p I
| `(tactic| obtainₛ $R:ident, $f:ident, $h:ident := ⟪$x:ident, $y:ident ∈ $X:term | $p:setFormula⟫ $[using $I:term]?) =>
  runGraph R f h x y X none p I

elab "obtainₛ " D:ident ", " h:ident " := " "⟪" "∅" "[" M:term "]" "⟫" : tactic =>
  runEmpty D h M

syntax "obtainₛ " ident ", " ident " := " "⟪" wCarrier "⟫" (" using " term)? : tactic
syntax "obtainₛ " ident ", " ident " := " "⟪" ident " ∈ " wCarrier " | "
    setFormula "⟫" (" using " term)? : tactic

elab_rules : tactic
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$s:wCarrier⟫ $[using $I:term]?) =>
  runCarrier D h s none I
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$x:ident ∈ $s:wCarrier | $p:setFormula⟫ $[using $I:term]?) =>
  runCarrier D h s (some (x,p.raw)) I

syntax (priority := high) "obtainₛ " ident ", " ident " := " "⟪" wCarrier "⟫"
    (" using " term:max)? &" via " term,+ : tactic

elab_rules : tactic
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪$s:wCarrier⟫ $[using $I:term]? via $args:term,*) => do
  if let `(wCarrier| ranₛ($F:term)) := s then
    return ← runRange D h F I args.getElems
  let #[arg] := args.getElems | throwErrorAt s "载体构造只需一份模型证据"
  runCarrier D h s none I (some arg)

end YesMetaZFC.SetTheory.Witness
