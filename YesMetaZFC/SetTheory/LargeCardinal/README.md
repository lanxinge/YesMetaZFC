# 大基数、迭代树与 $L(\mathbb{R})$ 的决定性

本目录在模型内部形式化 Woodin 基数、短扩展器（short extenders）、迭代树（iteration trees）、弹性类型（elastic types）、辅助闭博弈与实数吸收理论，并以 **“ZFC + 真类个 Woodin 基数 $\Longrightarrow L(\mathbb{R}) \models \mathrm{AD}$”** 为核心主定理。

- **主定理入口**：[Determinacy/LReal.lean](Determinacy/LReal.lean) 中的 `wd_lr_ad_l`
  - 输入：模型 $\mathcal{M}$ 满足 $\mathrm{ZFC}$，且内部存在真类个 Woodin 基数（`Wd_proper_d`）；
  - 输出：$\mathcal{M}$ 满足对象语言句子 `Axioms.lr_ad`（经 [PayoffQuerySound.lean](../InnerModel/Relative/PayoffQuerySound.lean) 的 `lr_ad_axiom_sat_l`，等价于其规范相对可构造内模型 $L(\mathbb{R})$ 满足决定性公理 $\mathrm{AD}$）。
- **证明大纲与数学说明**：详见 [markdown/LR_AD.md](../../../markdown/LR_AD.md)。
- **命名空间约定**：所有数学声明均位于 `YesMetaZFC.SetTheory.LargeCardinal` 命名空间，源文件按数学职责划分为以下八个子目录。

---

## 模块导航与阅读顺序

| 子目录 | 核心数学内容 |
| --- | --- |
| [1. Cardinals](Cardinals/README.md) | Woodin 基数的 $A$-strong 刻画、派生测度、下方可测基数的无界性、秩界与包含指定参数的初始可数传递源 |
| [2. Extender](Extender/README.md) | 模型内部短扩展器、有限支撑超幂、内部 Łoś 定理、直接极限的良基性、秩段保持与跨模型两步复制 |
| [3. Iteration](Iteration/README.md) | 迭代树、活动边、两步复制历史、$P_n$ 全前驱递归、可数 nice $\omega$-树向原秩层的初等返回定理与 $\omega_1$-弱可迭代性 |
| [4. Types](Types/README.md) | 后继秩层中的内部类型、前驱算子、弹性类型（elastic types，Neeman 3.13）、一步伸展（3.22–3.23）与局部不可分辨对 |
| [5. Game](Game/README.md) | 三阶段辅助闭博弈（Type Game）、历史恢复、Gale–Stewart 闭博弈决定性实例，以及地面策略与 $\mathrm{Col}(\omega,\delta)$ 泛型策略的二择一（Neeman 6.1–6.10） |
| [6. Demand](Demand/README.md) | 奇祖先深度调度、内部幂集编码与可数枚举、demanding 运行与非偶数共尾枝上的任务全覆盖 |
| [7. Absorption](Absorption/README.md) | 实数与稠密任务的联合吸收列、交换返回因子、派生模型实数迹相等 $\mathbb{R}^*[H] = \mathbb{R} \cap P$、$\Sigma_1(\mathbb{R})$ 单向正确性与备用 Woodin 高度提升 |
| [8. Determinacy](Determinacy/README.md) | 正负查询树、坍缩覆盖、双树决定性与胜策秩、最小坏收益反证，以及规范策略实数的下传与最终 $L(\mathbb{R}) \models \mathrm{AD}$ 证明 |

---

## 核心架构与技术脉络

1. **模型内部解释**：`Woodin_d` 在 $V_\delta$ 中量化带谓词的内部初等嵌入，`Wd_proper_d` 要求 Woodin 基数在模型内部序数中无界。所有大基数对象、公式编码、满足关系、超幂代表与初等嵌入均在背景模型内部构造，不要求背景模型在外部良基或内部 $\omega$ 标准。
2. **扩展器与迭代树返回**：
   - `Extender` 层从有限支撑测度族构造约化幂分量与直接极限，利用 $\mathrm{ZF} + \mathrm{DC}$ 下的可数共同纤维排除内部下降链，证明极限良基性。
   - `Iteration` 层维护迭代树与跨模型复制历史；通过联合尝试树（joint attempt tree）与移位下降秩反证，证明可数 nice $\omega$-树必有共尾良基枝返回原秩层 $V_\theta$（完成 Neeman Theorem 2.3 与 Corollary 2.4）。
3. **类型博弈与双树决定性**：
   - `Types` 与 `Game` 层在后继秩层 $V_{\nu+1}$ 中编码 $V_\nu$ 的满足关系与弹性类型，建立三阶段辅助闭博弈并保留坐标排列与角色恢复。
   - 由闭博弈决定性导出“地面模型获胜策略 vs. $\mathrm{Col}(\omega,\delta)$ 泛型扩张获胜策略”的二择一，进而证明双树决定性（Twin-Tree Determinacy）：正负两棵查询树在坍缩扩张中互斥且联合覆盖全部实数，从而在地面模型中确定唯一赢家及反方反例树的序数秩。
4. **实数吸收与高度提升反证**：
   - `Demand` 与 `Absorption` 层沿迭代分支按奇祖先深度调度，同时吸收测试壳 $P$ 中的实数与稠密任务，使极限派生模型满足 $\mathbb{R}^*[H] = \mathbb{R} \cap P$，并保持返回初等嵌入的交换方块。
   - 利用备用 Woodin 基数吸收代表测试壳高度 $\beta$ 的良序实数码，在不改变已吸收的乘积泛型 $H$ 与实数族 $\mathbb{R}^*$ 的前提下将模型高度提升至 $\beta$ 以上。
   - 原反例收益所在的较低 Jensen 层与派生模型中的最小坏收益在背景坍塌下精确识别为同一集合；将派生模型中得到的获胜策略编码为实数（属于 $\mathbb{R} \cap P$），连同 $\Delta_0$ 获胜条件一并传回原模型，即与反例的非决定性矛盾。

---

## 关联支撑模块

| 模块位置 | 职责说明 |
| --- | --- |
| [Model/SetTheory/Internal](../../Model/SetTheory/Internal/README.md) | 内部集合结构码、有限指令程序、真值表、Lévy 反射、内部超幂及模型间初等映射 |
| [Model/Forcing/Collapse](../../Model/Forcing/Collapse/README.md) | 有限支撑坍缩乘积、前缀名称、尾部自同构齐性、派生实数空间 $\mathbb{R}^*$ 与“无新实数”定理 |
| [SetTheory/InnerModel/Relative](../InnerModel/Relative/README.md) | 规范相对内模型 $L(\mathbb{R})$、收益集呈示、最小坏码选取及带符号见证 |
| [SetTheory/Descriptive/Game](../Descriptive/Game/README.md) | 内部无限博弈策略、Gale–Stewart 闭博弈决定性及有限局面空间的策略实数编码 |

---

## 假设边界与未完成扩展

- **大基数前提**：当前主定理采用 **$\mathrm{ZFC}$ + 真类个 Woodin 基数**。Neeman 原文（Theorem 8.24）中较弱的“$\omega$ 个 Woodin 基数 + 上方一个可测基数”前提仍需额外形式化测度尾部的复制返回构造，尚不能直接套用当前的备用 Woodin 高度提升步骤。
- **辅助域前提**：编码版 demanding 入口使用内部幂集单射 $U_1 \hookrightarrow \mathcal{P}(\delta)$ 及非空最小第一辅助域条件（详见 [LR_AD.md](../../../markdown/LR_AD.md)）。
- **等价刻画**：当前 `Woodin_d` 采用 $V_\delta$ 内的 $A$-strong 刻画并给出了对象公式与语义对应；与其他常见 Woodin 基数定义之间的完整形式化等价尚未单独展开。

```bash
# 单独构建 L(ℝ) ⊨ AD 主定理模块或整个大基数目录
lake build YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LReal
lake build YesMetaZFC.SetTheory.LargeCardinal
```
