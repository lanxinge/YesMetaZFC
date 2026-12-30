# 主库源码地图

[项目首页](../README.md) · [定理与前提总表](../markdown/TROPHIES.md) · [环境与构建](../markdown/RESTORE.md)

从 [YesMetaZFC.lean](../YesMetaZFC.lean) 查看默认入口的直接导入。模块名按文件路径去掉 `.lean` 并把斜杠换成点。例如 [Pmax/Closure/WitnessForced.lean](SetTheory/Pmax/Closure/WitnessForced.lean) 可用 `import YesMetaZFC.SetTheory.Pmax.Closure.WitnessForced`。目录可以只存放若干模块，导入前请确认同名的 `.lean` 文件存在。

| 想查的内容 | 导览与起点 |
| --- | --- |
| 写公式、给定假设作一阶推导 | [逻辑](Logic/README.md) → [一阶推导](Logic/FirstOrder/README.md) → [集合论的形式推导](Logic/FirstOrder/Nonlogical/BasicSetTheory/README.md) |
| 检查内部证明码、构造不动点 | [形式系统](Logic/FirstOrder/FormalSystem/README.md) → [ProofT](Logic/FirstOrder/FormalSystem/Metatheory/ProofT/README.md) → [纯语言 ZFC](Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/README.md) |
| 解释公式、构造模型、使用可靠性或完备性 | [通用模型论](Model/README.md)、[集合论模型](Model/SetTheory/README.md)、[Zermelo 模型](Model/Zermelo/README.md)、[ZFC 语义](Model/ZFC/README.md) |
| 算术与反推数学 | 对照[句法与推导](Logic/Arithmetic/README.md)和[算术模型与保守性](Model/Arithmetic/README.md) |
| 对象集合论、序数和基数 | [集合论](SetTheory/README.md)、[序数](SetTheory/Ord/README.md)、[基数](SetTheory/Card/README.md)、[不可达基数](LargeCardinals/README.md) |
| 内模型与细结构 | [内模型](SetTheory/InnerModel/README.md)、[Jensen](SetTheory/InnerModel/Jensen/README.md)、[Dodd–Jensen](SetTheory/InnerModel/DoddJensen/README.md) |
| 大基数、迭代与决定性 | [大基数](SetTheory/LargeCardinal/README.md)、[迭代树](SetTheory/LargeCardinal/Iteration/README.md)、[描述集合论](SetTheory/Descriptive/README.md)、[决定性](SetTheory/LargeCardinal/Determinacy/README.md) |
| 力迫、理想、平稳塔与最大性 | [力迫](Model/Forcing/INDEX.md)、[理想](SetTheory/Ideal/README.md)、[平稳塔](SetTheory/Stationary/README.md)、[Pmax](SetTheory/Pmax/README.md) |
| 自动化与外部定理 | [策略与 DSL](Tactic/README.md)、[浅反射](Tactic/Shallow/README.md)、[可选 mathlib 包](../MathlibBridge/README.md) |

[Basic](Basic.lean) 汇集逻辑、集合论、策略、非逻辑推导及定义审计。算术和 Pmax 等分支可独立导入。`lake --wfail build` 只覆盖默认入口的依赖，`python scripts/lean_cache.py build` 按主包源码枚举全部模块。选定范围时可以添加例如 `--scope YesMetaZFC.SetTheory.Pmax`。
