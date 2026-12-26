import YesMetaZFC.Tactic.Shallow.Meaning
import YesMetaZFC.Tactic.Shallow.Report
import YesMetaZFC.Tactic.Shallow.Statement

/-! # 浅反射原型的战术基础

这里提供不依赖 mathlib 的参数布局、读法预览、一阶公式与模型目标生成器。
下游 agent 使用 Lean 原生证明时，在可选包中导入 `YesMetaZFCMathlib`，即可使用
`#shallowₛ`、`shallowₛ` 与 `reflectₛ`。用法见 Shallow/README.md。
-/
