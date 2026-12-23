import YesMetaZFC.Tactic.Slim.Rewrite
import YesMetaZFC.Tactic.Slim.Simplify

/-! # 作用域内的短证明

用 `open scoped YesMetaZFC.Tactic.Slim` 在当前文件或章节启用。
等式与化简器复用 Lean 的匹配、规则表和未用参数诊断。
依赖集合论的有限赋值重排另由 `YesMetaZFC.Tactic.Slim.Exchange` 提供。
-/
