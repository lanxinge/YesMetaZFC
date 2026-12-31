# Forcing 模块目录与阅读顺序

本目录包含力迫法（Forcing）的完整形式化体系：从通用预序与正则开布尔完备化、外部/内部布尔名称模型，到任意地模型的泛型商扩张、连续统假设（CH）的双侧独立性，以及两步力迫与任意内部序数长度的有限/可数支撑超限迭代（含 CCC、Properness 与可数闭保持定理）。

- **总导入入口**：`import YesMetaZFC.Model.Forcing`（已由 `YesMetaZFC.Model` 导出；也可按下方子目录按需导入）。
- **命名空间**：通用与外部力迫声明位于 `YesMetaZFC.Model.Forcing`，地模型内部力迫声明位于 `YesMetaZFC.Model.Forcing.Internal`。
- **配套文档**：[力迫架构与接口指南（README.md）](README.md) · [超限支撑迭代专题说明（ITERATION.md）](ITERATION.md)

---

## 1. 顶层子目录职责

| 目录 | 数学职责与核心内容 |
| --- | --- |
| [Order](Order/README.md) | 条件预序（`PO_pre` / `PO_ord`）、相容性与反链、稠密集与预稠密集、保序/保相容/稠密映射、分离商（separative quotient）及有限序列树条件 |
| [Boolean](Boolean/README.md) | 布尔代数非零元偏序、正则开集完备布尔代数（$\mathrm{RO}(P)$）、规范稠密嵌入及布尔代数的模型内部集合编码 |
| [External](External/README.md) | 宿主层面的小图名称求值、相对名称域、一阶公式力迫真值对应与可数稠密族上的 Rasiowa–Sikorski 泛型滤子构造 |
| **内部名称与泛型扩张**（见下表） | 地模型内部名称、带条件双模拟、名称泛型商、内部力迫真值定理、$\mathrm{ZF}/\mathrm{ZFC}$ 公理保持、自同构及弱齐性 $\mathrm{OD}/\mathrm{HOD}$ 比较 |
| [Stage](Stage/README.md) | 力迫偏序间的完全嵌入（complete embeddings）、复合律、阶段名称搬运、原子力迫双向保持、泛型滤子回拉与扩张模型嵌入 |
| [TwoStep](TwoStep/README.md) | 两步迭代偏序 $P * \dot{Q}$、二步名称转换、泛型滤子双向分解、单次二步扩张与双重扩张的同构（`two_step_iso_l`），以及 CCC、Properness 与可数闭的两步保持 |
| [CCC](CCC/README.md) | 可数链条件（CCC）的对象语言定义、有限部分函数偏序的 $\Delta$-系统/归纳 CCC 证明、可能值基数上界与无限基数保持 |
| [Proper](Proper/README.md) | 主条件（master conditions）、内部可数初等子模型、$N[G] \prec H(\chi)[G]$ 全内部初等提升，以及 Proper 力迫对 $\omega_1$、可数性反射、旧集合可数覆盖与 $\omega$-共尾性的保持 |
| [Closed](Closed/README.md) | 内部可数递降链与可数闭偏序；$\mathrm{ZF} + \mathrm{DC}$ 下可数闭推出可数分配性，以及 $\mathrm{ZFC}$ 下可数闭预序的 Properness 证明 |
| [Distributive](Distributive/README.md) | $\mathrm{ZF}$ 下可数分配性扩张不新增实数、不新增旧集合上的 $\omega$-序列与可数子集，反射可数性并保持 $\omega_1$ |
| [Iteration](Iteration/README.md) | 坐标部分函数条件表示、模型内部超限递归、有限/可数支撑极限，以及有限支撑 CCC 保持、可数支撑 Properness 保持（含极限主前缀融合）与可数闭保持 |
| [Applications](Applications/README.md) | 参数化 Cohen 添加 $\mathrm{Add}(\omega,\kappa)$、[理想 Laver 力迫的新鲜函数谱与可数近似](Applications/Laver/Internal/README.md)、弱齐性力迫与 $\mathrm{OD}/\mathrm{HOD}$ 比较、可数部分函数坍缩、$\mathrm{ZFC}+\mathrm{CH}$ 与 $\mathrm{ZFC}+\neg\mathrm{CH}$ 模型及 $\mathrm{CH}$ 在 ZFC 中的双侧不可证性 |

### 内部力迫核心子目录（`YesMetaZFC.Model.Forcing.Internal`）

| 目录 | 职责说明 |
| --- | --- |
| [Names](Names/README.md)、[Check](Check/README.md) | 地模型内部名称定义、传递支撑、规范名称 $\check{x}$ 的内部递归与求值还原 |
| [Atomic](Atomic/README.md)、[Truth](Truth/README.md) | 内部带条件双模拟（等号与隶属原子力迫）、一阶公式力迫翻译、序同余与完整力迫真值定理 |
| [Extension](Extension/README.md) | 内部名称模泛型等价关系的商模型构造、基础公理条目归纳及完整 $\mathrm{ZF}/\mathrm{ZFC}$ 公理模式保持 |
| [Functions](Functions/README.md)、[Maximum](Maximum/README.md) | 泛型函数名称、内部名称混合（mixing）、累积层最小规范代表及最大值原理（Maximum Principle） |
| [Ground](Ground/README.md)、[Embedding](Embedding/README.md) | 地模型对象嵌入、序数保持（不增加新序数）、旧子集恢复与模型间嵌入接口 |
| [Automorphism](Automorphism/README.md)、[Homogeneous](Homogeneous/README.md) | 偏序自同构诱导的名称置换、力迫不变性、弱齐性力迫与 $\mathrm{HOD}^{M[G]} \subseteq e[\mathrm{HOD}^M]$ 恢复定理 |
| [Reflection](Reflection/README.md) | 结合 Lévy 反射的全局力迫判据与公理全局被迫使定理 |
| [Collapse](Collapse/README.md) | 可数闭坍缩、有限序列坍缩、有限支撑坍缩乘积及 $L(\mathbb{R}) \models \mathrm{AD}$ 主线所用的对称派生实数 $\mathbb{R}^*$ |

---

## 2. 推荐阅读路线（按数学依赖递进）

| 阶段 | 推荐阅读目录 | 核心收获 |
| --- | --- | --- |
| **阶段 1：通用偏序与布尔完备化** | [Order](Order/README.md) $\to$ [Boolean](Boolean/README.md) | 条件加强方向约定（$p \le q$ 表示 $p$ 更强）、相容性、分离商、正则开集完备布尔代数与规范稠密嵌入 |
| **阶段 2：外部名称与相对域扩张** | [External](External/README.md) $\to$ [Applications/Cohen](Applications/Cohen/README.md) | 宿主小图名称求值、相对名称域上的真值对应及单个 Cohen 实数的添加示例 |
| **阶段 3：地模型内部名称与泛型商** | [Names](Names/README.md) $\to$ [Check](Check/README.md) $\to$ [Atomic](Atomic/README.md) $\to$ [Truth](Truth/README.md) $\to$ [Extension](Extension/README.md) | 任意（含外部非良基）地模型内部的规范名称递归、泛型商结构、力迫真值定理与 $\mathrm{ZFC}$ 公理保持 |
| **阶段 4：CH 独立性与基数保持** | [CCC](CCC/README.md) $\to$ [Closed](Closed/README.md) $\to$ [Distributive](Distributive/README.md) $\to$ [Applications/Continuum](Applications/Continuum/README.md) | 参数化 Cohen 添加 $\mathrm{Add}(\omega,\kappa)$、可数闭坍缩、基数与共尾性保持、$\mathrm{ZFC}+\mathrm{CH}$ / $\mathrm{ZFC}+\neg\mathrm{CH}$ 模型及 $\mathrm{CH}$ 独立性定理 |
| **阶段 5：两步力迫与阶段嵌入** | [Maximum](Maximum/README.md) $\to$ [Stage](Stage/README.md) $\to$ [TwoStep](TwoStep/README.md) | 混合闭名称库与最大值原理、完全嵌入下的名称搬运、两步泛型分解与单次/分步扩张同构 |
| **阶段 6：超限支撑迭代与 CCC 保持** | [Iteration/Condition](Iteration/Condition/README.md) $\to$ [Stage](Iteration/Stage/README.md) $\to$ [Limit](Iteration/Limit/README.md) $\to$ [Recursion](Iteration/Recursion/README.md) $\to$ [FiniteSupport](Iteration/FiniteSupport/README.md) | 任意内部序数长度的有限/可数支撑力迫迭代存在唯一性、有限支撑直接并刻画与全阶段 CCC 保持 |
| **阶段 7：初等子模型提升与 Proper 迭代** | [Proper](Proper/README.md) $\to$ [TwoStep/Proper](TwoStep/Proper/README.md) $\to$ [Iteration/Fusion](Iteration/Fusion/README.md) $\to$ [Iteration/Proper](Iteration/Proper/README.md) | $N[G] \prec H(\chi)[G]$ 提升、二步主条件双向分解、极限主前缀融合、区间迭代引理与全阶段 Properness 保持 |
| **阶段 8：可数闭迭代与塌缩序列反射** | [Iteration/Closed](Iteration/Closed/README.md) $\to$ [Collapse/Iteration.lean](Collapse/Iteration.lean) | 可数支撑迭代的可数闭保持、可数闭推出 Properness，以及参数化闭坍缩迭代对实数与可数子集的保持 |

---

## 3. 常用核心定理速查表

| 应用场景 | 所在文件与核心声明 |
| --- | --- |
| 任意预序的分离商与正则开布尔完备化 | [Order/Tree.lean](Order/Tree.lean)：`sep_order_l`；[Boolean/Completion.lean](Boolean/Completion.lean)：`ro_algebra_l`、`ro_dense_l` |
| 任意地模型的泛型商扩张保持 $\mathrm{ZF}$ / $\mathrm{ZFC}$ | [Extension/Choice.lean](Extension/Choice.lean)：`preserves_zf_l`、`preserves_zfc_l`；[Truth/Truth.lean](Truth/Truth.lean)：`forcing_truth_l` |
| 连续统假设（CH）的双侧模型与独立性 | [Continuum/CH.lean](Applications/Continuum/CH.lean)：`ch_model_l`；[NotCH.lean](Applications/Continuum/NotCH.lean)：`not_ch_model_l`；[Independence.lean](Applications/Continuum/Independence.lean)：`ch_independent_l` |
| 两步力迫扩张与分步迭代扩张的同构 | [TwoStep/Names/Isomorphism.lean](TwoStep/Names/Isomorphism.lean)：`two_step_iso_l` |
| 任意内部序数长度的有限/可数支撑迭代构造 | [Iteration/Recursion/Basic.lean](Iteration/Recursion/Basic.lean)：`row_iteration_l`、`row_iteration_unique_l` |
| 有限支撑迭代的 CCC 保持（及 Cohen 实例） | [FiniteSupport/RecursionCCC.lean](Iteration/FiniteSupport/RecursionCCC.lean)：`row_iteration_ccc_exists_l`；[Cohen/FiniteSupport.lean](Applications/Cohen/FiniteSupport.lean)：`cohen_iteration_ccc_l` |
| 可数支撑迭代的 Properness 保持与基数/覆盖保持 | [Proper/Preservation.lean](Iteration/Proper/Preservation.lean)：`row_iteration_proper_l`；[Proper/Extension.lean](Iteration/Proper/Extension.lean)：`row_iteration_preserves_l` |
| 可数支撑迭代的可数闭保持（及坍缩实例） | [Closed/Induction.lean](Iteration/Closed/Induction.lean)：`row_iteration_closed_exists_l`；[Collapse/Iteration.lean](Collapse/Iteration.lean)：`collapse_iteration_preserves_l` |
| 偏序自同构、不增加序数与弱齐性 $\mathrm{HOD}$ 比较 | [Ground/Ordinals.lean](Ground/Ordinals.lean)：`check_map_ordinals_l`；[Homogeneous/HOD.lean](Homogeneous/HOD.lean)：`whom_hod_comparison_l`、`whom_hb_comparison_l` |

---

## 4. 维护约定

新增力迫模块请按数学职责放入对应子目录，并同步更新该子目录的 `README.md`。全源构建脚本直接扫描所有 `.lean` 源文件，无需单独维护静态模块清单。跨领域的通用集合论或内模型基础仍置于 `YesMetaZFC/SetTheory` 或 `YesMetaZFC/Model/SetTheory` 中。
