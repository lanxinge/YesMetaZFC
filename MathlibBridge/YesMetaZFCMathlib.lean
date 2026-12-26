import YesMetaZFCMathlib.Command
import YesMetaZFCMathlib.Local

/-! # 将 mathlib 定理解释到 YesMetaZFC 的一阶模型

* `#shallowₛ Set.image_inter` 预览模型参数、见证和所需理论。
* `shallowₛ Set.image_inter` 生成闭句和模型证明，并在 KP 中导出普通推导。
* `reflectₛ Set.image_inter` 在已有模型目标中实例化同一定理。
* 自定义定义可用 `@[shallow_unfold]` 指明要展开的缩写。

仅需局部战术时可导入 `YesMetaZFCMathlib.Local`。用法和数学边界见本包 README。
-/
