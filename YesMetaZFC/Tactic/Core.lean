import YesMetaZFC.Tactic.Balance
import YesMetaZFC.Tactic.Forward
import YesMetaZFC.Tactic.Slots
import YesMetaZFC.Tactic.LocalAlias
import YesMetaZFC.Tactic.Slim

/-!
# 不依赖数学模块的证明语法

定义和定理的参数复用、局部结论、存在消去与配平随根节点导入。
按需打开 `YesMetaZFC.Tactic.Slim` 可缩短改写和化简产生的证明。
依赖模型构造定理的记号由上层入口提供。
-/
