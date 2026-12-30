# 大基数、迭代树与 $L(A,\mathbb R)$ 的决定性

本目录在模型内部形式化 Woodin 基数、短扩展器、迭代树、弹性类型、辅助闭博弈与实数吸收。主定理从 ZFC、一列严格递增的 $\omega$ 个 Woodin 基数及其上一个可测基数推出 $\forall A\in\Gamma^\infty,\ L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}$。

- [主定理](Determinacy/LRealPlus.lean) 中的 `wd_ub_lar_ad_plus_dc_d` 给出纯隶属语言推导。
  - 模型 $\mathcal{M}$ 满足 $\mathrm{ZFC}$，并给出内部 $\omega$ 上严格递增的 Woodin 序列（`Wd_sequence_d`），取值全部低于同一个可测基数（`Measurable_d`）。
  - `wd_gamma_lar_ad_plus_dc_l` 对内部泛 Baire 集 $A$ 给出 `lar_model_l hZF A` 满足 `Axioms.ad_plus_dc`。空谓词由 `wd_lr_ad_plus_dc_d` 给出 `Axioms.lr_ad_plus_dc`。
  - `wd_tc_lar_ad_plus_dc_l` 只需每项 Woodin 的坍缩各有一对覆盖树。[`wd_bounded_lar_ad_plus_dc_d`](Determinacy/BoundedPlus.lean) 进一步给出对所有参数同时有效的单个检验坐标。[原 AD 定理](Determinacy/LReal.lean) 及其大基数闭句仍然保留。
  - [`ub_lar_ad_plus_iff_dc_d`](Determinacy/LarPlus.lean) 在 ZF 中给出原 AD⁺ 闭句与联合闭句的等价。只关心 DC 时，[`lar_dc_d`](../InnerModel/Relative/LarDC.lean) 适用于所有实数集参数，且只用 ZFC。
- [带谓词的证明大纲](Determinacy/README.md) 说明如何同步返回谓词与实数。[原无参证明](../../../markdown/LR_AD.md) 详述迭代和高度提升。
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
| [7. Absorption](Absorption/README.md) | 实数与稠密任务的联合吸收、派生实数迹 $\mathbb R^*[H]=\mathbb R\cap P$、谓词迹 $A\cap\mathbb R^*[H]$、查询见证的返回及正规测度尾迭代 |
| [8. Determinacy](Determinacy/README.md) | 正负查询树、坍缩覆盖、双树胜策与反方树秩、最小反例选取、比较表编码和 $L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}$ 的形式推导 |
| [扩展器专题](Extender/Overview.lean) | [Seed](Extender/Seed/README.md) 从种子得到有限支撑族，[Sigma](Extender/Sigma/README.md) 比较正次数商 |
| [迭代树专题](Iteration/README.md) | [Degree](Iteration/Degree/README.md) 处理给定区间的次数、后继移位与极限 |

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
   - 同步复制携带正规测度的高层返回图，吸收极限处的低秩限制等于原返回图。正规尾迭代逐点固定旧低秩段，末模型的高度超过测试壳，保留同一乘积泛型 $H$ 和派生实数族 $\mathbb{R}^*$。
   - 在查询树吸收和正规尾迭代两处，[`ap_background_image_l`](../../Model/Forcing/Ground/BaireReturn.lean) 将谓词名字的返回值识别为 $A\cap\mathbb R^*[H]$。据此在共同的 Jensen 层上恢复同一反例收益，传回编码为实数的胜策，排除反例。

---

## 关联支撑模块

| 模块位置 | 职责说明 |
| --- | --- |
| [Model/SetTheory/Internal](../../Model/SetTheory/Internal/README.md) | 内部集合结构码、有限指令程序、真值表、Lévy 反射、内部超幂及模型间初等映射 |
| [Model/Forcing/Collapse](../../Model/Forcing/Collapse/README.md) | 有限支撑坍缩乘积、前缀名称、尾部自同构齐性、派生实数空间 $\mathbb{R}^*$ 与“无新实数”定理 |
| [SetTheory/InnerModel/Relative](../InnerModel/Relative/README.md) | 规范相对内模型 $L(A,\mathbb R)$、收益集呈示、最小坏码及带符号的传递见证 |
| [SetTheory/Descriptive/FilterReading](../Descriptive/FilterReading.lean) | 用泛 Baire 性质得到条件下的稠密判定 |
| [SetTheory/Descriptive/Game](../Descriptive/Game/README.md) | 内部无限博弈策略、Gale–Stewart 闭博弈决定性及有限局面空间的策略实数编码 |

---

## 假设边界与未完成扩展

- **大基数前提**。主定理使用一列递增的 $\omega$ 个 Woodin 和其上一个可测基数。序列首项用于双树反射，后继指标仍给出同一可测界内的 $\omega$ 序列。
- **辅助域前提**：编码版 demanding 入口使用内部幂集单射 $U_1 \hookrightarrow \mathcal{P}(\delta)$ 及非空最小第一辅助域条件（详见 [LR_AD.md](../../../markdown/LR_AD.md)）。
- **等价刻画**：当前 `Woodin_d` 采用 $V_\delta$ 内的 $A$-strong 刻画并给出了对象公式与语义对应；与其他常见 Woodin 基数定义之间的完整形式化等价尚未单独展开。

```bash
# 单独构建 AD⁺ + DC 主定理模块或整个大基数入口
lake --wfail build +YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LRealPlus
lake --wfail build +YesMetaZFC.SetTheory.LargeCardinal
```
