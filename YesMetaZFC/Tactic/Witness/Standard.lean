import YesMetaZFC.Tactic.Witness.Maps
import YesMetaZFC.SetTheory.Ord.Natural

/-!
# 已有标准构造的局部见证

限制和恒等映射使用图本身的解释。后继由 KP 构造，最小归纳集在 ZF 层构造。
这些见证只给出存在定理提供的规格，不能由自双射性质反推逐点恒等。
-/

namespace YesMetaZFC.SetTheory.Witness
open Lean Meta Elab Tactic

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
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪succₛ($X:term)⟫ $[via $e:term]?) =>
  runSuccessor D h X e
| `(tactic| obtainₛ $D:ident, $h:ident := ⟪ωₛ[$M:term]⟫ $[via $e:term]?) =>
  runOmega D h M e

end YesMetaZFC.SetTheory.Witness
