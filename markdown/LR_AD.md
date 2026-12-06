# 真类 Woodin 基数与 $L(\mathbb{R})$ 的决定性（数学路线说明）

本文档说明主定理 `wd_lr_ad_l` 的精确数学陈述、证明各阶段的接口衔接以及关键技术不变量。模块目录导航见 [YesMetaZFC/SetTheory/LargeCardinal/README.md](../YesMetaZFC/SetTheory/LargeCardinal/README.md)。

---

## 1. 定理陈述与语义约定

对任意一阶隶属结构 $\mathcal{M}$，已形式化证明：

$$
\mathcal{M} \models \mathrm{ZFC},\qquad
\forall \alpha \in \mathop{\mathrm{Ord}}\nolimits^{\mathcal{M}}\ \exists \delta > \alpha\;\mathcal{M} \models \text{“}\delta\text{ 是 Woodin 基数”}
\quad\Longrightarrow\quad \mathcal{M} \models \mathrm{AD}^{L(\mathbb{R})}.
$$

- **代码入口**：[Determinacy/LReal.lean](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean) 中的 `wd_lr_ad_l`。
  - 输入假设：`M.Models ZFC` 与 `Wd_proper_d`（Woodin 基数在 $\mathcal{M}$ 的序数中无界）；
  - 输出结论：`M.SatisfiesSentence Axioms.lr_ad`。
  - 语义对应：[PayoffQuerySound.lean](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffQuerySound.lean) 中的 `lr_ad_axiom_sat_l` 将该一阶句子与相对 Jensen 内模型 `lr_model_l` 满足决定性公理 `Axioms.ad_axiom` 等价连接。
- **内部对象解释**：
  - **实数**是模型内部的集合函数 $\omega \to \omega$，**策略**是模型内部全体有限局面上的 $\omega$-值函数。
  - **决定性公理（AD）** 量化 $L(\mathbb{R})$ 内部的所有收益集 $A \subseteq \omega^\omega$，断言必有一方存在获胜策略。
  - **规范内模型 $L(\mathbb{R})$** 以传递闭包 $\mathrm{TC}(\{\mathbb{R}\})$ 为起层按相对 Jensen $J$-层级构造；`lr_model_zf_l` 仅需背景满足 $\mathrm{ZF}$ 即保证 $L(\mathbb{R}) \models \mathrm{ZF}$ 且包含背景模型的全部序数与实数。模型内部的 $\omega$ 不假定在外部标准。
- **Woodin 基数定义**：采用 $V_\delta$ 中的 $A$-strong 刻画（参考 [Welch，Definition 4.5 & Theorem 4.6](https://people.maths.bris.ac.uk/~mapdw/Birkbeck-NDJFL.pdf#page=15)）：$\delta$ 是强不可达基数，且对任意 $A \subseteq V_\delta$，存在 $\kappa < \delta$，使得对任意 $\nu < \delta$，都在 $V_\delta$ 内存在临界点为 $\kappa$、满足 $j(\kappa) > \nu$、目标包含 $V_\nu$ 且将谓词 $A \cap V_\kappa$ 保持至 $A \cap V_\nu$ 的带谓词初等嵌入。定义与对象公式对应见 [WoodinInitial.lean](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean)。

---

## 2. 证明主线与核心接口

整个证明以反证法组织：假设 $L(\mathbb{R})$ 中存在非决定的博弈收益集，提取最小反例后，在可数传递初等源上通过迭代树吸收实数并提升高度，最终将派生模型中的获胜策略传回原模型导出矛盾。

| 证明阶段 | 核心可调用入口 | 产出的数学对象与性质 |
| --- | --- | --- |
| **1. 提取原反例** | [PayoffQuerySound.lean](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffQuerySound.lean)：`lr_counterexample_data_l` | 固定二值实数参数 $a$、序数定义码、非决定收益集及其 $\Delta_0$ 非决定性证书 |
| **2. 初始可数传递源** | [WoodinInitial.lean](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean)：`wd_initial_l` | 包含实数参数 $a$、$\omega$ 个 Woodin 基数列及一个上方备用 Woodin 基数的可数传递源 $N_0$、返回初等嵌入及初始坍缩泛型 |
| **3. 实数与稠密任务吸收** | [CounterLimit.lean](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/CounterLimit.lean)：`wd_counterexample_run_l`、`Ab_counter_run_d.limit_l` | 包含 $N_0$ 与反例资料的测试壳 $P$、完整迭代吸收运行、与返回嵌入组成的交换方块，以及精确相等的派生实数迹 $\mathbb{R}^*[H] = \mathbb{R} \cap P$ |
| **4. 高度提升与收益识别** | [CounterHeight.lean](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/CounterHeight.lean)：`wd_counterexample_height_l`；[CounterPayoff.lean](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/CounterPayoff.lean)：`wd_counterexample_payoff_l` | 利用备用 Woodin 吸收良序码使新源序数高度超过测试壳 $P$ 的高度 $\beta$，保持同一派生实数族 $\mathbb{R}^*$，并在较低 Jensen 层中找回原反例收益的精确原像 |
| **5. 固定参数双树决定性** | [TwinTreeOutward.lean](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean)：`qs_derived_det_l` | 证明在固定实数参数下，由任意序数码呈示的派生收益集在派生模型中必有内部获胜策略 |
| **6. 规范策略实数下传** | [GameCanonicalImage.lean](../YesMetaZFC/Model/SetTheory/Images/GameCanonicalImage.lean)：`det_canonical_image_l` | 将获胜策略编码为实数（落在 $\mathbb{R} \cap P$ 中），并将有界获胜断言沿初等嵌入下传回原模型 |
| **7. 最终反证终点** | [Determinacy/LReal.lean](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean)：`wd_lr_ad_l` | 下传的获胜策略直接反驳第 1 步的非决定性证书，从而证明 $L(\mathbb{R}) \models \mathrm{AD}$ |

---

## 3. 关键模块的数学设计

### 3.1 短扩展器、两步复制与 nice 树返回
- **内部有限支撑超幂**：`Extender` 层使用模型内部编码的函数族、有限支撑测度与关系商构造超幂。内部 Łoś 定理直接在模型自身的完整公式满足关系上证明；代表归一化、分量投影交换律、直接极限与传递坍缩均构造为模型内部的集合关系图。所属模型（owner model）与施加父模型（host model）各自维护独立的秩层、相对幂集与函数码。
- **跨模型复制与 nice $\omega$-树返回**：`Iteration` 层同时记录各节点模型、树序、分支嵌入、扩展器操作与跨模型复制历史。后继步产生完整的两步复制方块，极限步对相容图取并。[NiceReturn.lean](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/NiceReturn.lean) 利用联合尝试树与移位高度沿树边的严格下降性质（结合基础公理反证），证明可数 nice $\omega$-树必有共尾良基枝以及返回原秩层 $V_\theta$ 的初等因子嵌入，并保持根嵌入复合式。

### 3.2 弹性类型与三阶段辅助闭博弈
- **弹性类型一步伸展**：[OneStep.lean](../YesMetaZFC/SetTheory/LargeCardinal/Types/OneStep.lean) 在后继秩层 $V_{\nu+1}$ 内用单一公式表达 $V_\nu$ 的满足关系与前驱类型算子，证明弹性类型（elastic types）在不可达最大强度扩展器下的一步伸展性质（Neeman 3.22–3.23），并完整保留子类型（subtype）与超过关系（exceeds）中允许的有限坐标排列。
- **辅助闭博弈（Type Game）**：在开局前固定重置高度、查询代码表与七条合法性规则；任意首次违规者判负，无限合法对局由玩家 I 获胜（因此对玩家 I 为闭博弈）。由 $\mathrm{ZFC}$ 下的 Gale–Stewart 定理得到获胜策略后，通过前缀因果性将服从辅助策略的对局投影回原博弈并恢复分支见证。关于坐标角色恢复与排列规则的详细技术处理见 [TYPE_GAME.md](TYPE_GAME.md)。

### 3.3 Demanding 调度与实数吸收
- **奇祖先深度调度**：奇枝上的吸收任务按奇祖先节点的深度进行对角调度。设某奇节点的奇深度为 $d+1$，令 $(i, e) = \mathop{\mathrm{unpair}}\nolimits(d)$（满足 $i \le d$），则从深度为 $i$ 的奇祖先枚举中取出第 $e$ 个任务对象，并沿分支嵌入搬运至当前节点处理。由于每条非偶数共尾枝在每个深度恰经过一个奇节点，深度为 $\langle i, e \rangle + 1$ 的节点必定服务深度 $i$ 处的第 $e$ 号任务，无需假设分支命中特定的全局轮号。
- **可数枚举与收缩拉回**：待吸收对象的可数枚举来自源模型内部的单射 $U_1 \hookrightarrow \mathcal{P}(\delta)$ 与有界函数码计数（覆盖新生成模型的全部相关字母）。通过收缩映射将树拉回并补全首层最小辅助域，使 demanding 分支输出直接对齐坍缩泛型与指定实数名称的求值。`ag_absorb_l` 接收可数源、Woodin 基数与秩层返回嵌入，输出带真实返回枝的吸收步。

### 3.4 对称坍缩实数 $\mathbb{R}^*$ 与“无新实数”定理
固定模型内部 $\omega$ 个 Woodin 基数列的有限支撑坍缩乘积 $\mathbb{Q}$ 及其泛型滤子 $H$，定义对称派生实数集：

$$
\mathbb{R}^*[H] = \bigcup_{n < \omega} \mathbb{R}^{N[H \restriction n]}.
$$

- 在 [Model/Forcing/Collapse](../YesMetaZFC/Model/Forcing/Collapse/README.md) 中，利用有限支撑乘积的**尾部自同构齐性**（固定有限前缀参数），证明带有限实数参数的断言可稳定下传至对应的前缀力迫扩张。
- 由于相对 Jensen 层 $L(\mathbb{R}^*)$ 中的每个对象均由 $\mathbb{R}^*$、一条内部有限实数参数序列（必落在某个共同有限前缀扩张 $N[H \restriction n]$ 中）以及地模型序数码唯一定义，尾部齐性保证了 **$L(\mathbb{R}^*[H])$ 中不会产生任何落在 $\mathbb{R}^*[H]$ 之外的新实数**——即派生模型 $L(\mathbb{R}^*[H])$ 内部的完整 Baire 空间恰好就是 $\mathbb{R}^*[H]$。

### 3.5 带返回嵌入的吸收列与 $\Sigma_1(\mathbb{R})$ 单向正确性
1. 固定原反例的实数参数 $a$，先取包含 $a$、Woodin 基数列及备用 Woodin 基数的可数秩层初等子模型 $N_0$，再取包含反例定义资料、$N_0$、返回嵌入及计数见证的测试壳 $P$（反坍塌逐点固定自然数与 $a$）。
2. 吸收列在每步状态中同步维护当前模型、坍缩乘积、已固定的有限前缀泛型、待吸收实数与稠密任务、返回因子嵌入及复制历史。在公平调度下，测试壳 $P$ 中的每个实数均被吸收为某个前缀名称的求值，同时前缀名称的回读又落入 $P$ 中，从而得到精确集合相等：

   $$
   \mathbb{R}^*[H] = \mathbb{R} \cap P.
   $$

3. 同一构造给出 $\Sigma_1(\mathbb{R})$ 单向正确性引理 `ab_lemma85_l`（[QueryHull.lean](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/QueryHull.lean)）：在派生模型中成立的带有限实数参数的 $\Sigma_1$ 存在见证，可通过共同的较低 Jensen 层提升回背景模型的真实 $L(\mathbb{R})$ 中。

### 3.6 最小坏收益、双树决定性与高度提升反证
- **双树决定性排除最小坏收益**：在固定实数参数 $a$ 下，若存在序数码定义了非决定收益，可取最小坏序数码（由“无新序数”与尾部齐性知该最小码属于地模型且由顶条件迫使）。构造正、负两棵查询树，其分支在坍缩扩张中分别生成见证实数属于或不属于该最小坏收益的可数源与泛型。由 $\Sigma_1(\mathbb{R})$ 单向正确性知两棵树的投影在真实 $L(\mathbb{R})$ 中互斥，且在坍缩扩张中覆盖全部实数；应用双树决定性定理即得地面获胜策略，导出固定参数收益的决定性（`qs_derived_det_l`）。
- **备用 Woodin 高度提升**：取测试壳 $P$ 的可数序数高度 $\beta$ 并将其编码为良序实数。在备用 Woodin 基数以下选取覆盖原坍缩乘积 $\mathbb{Q}$ 与规范名称的共同低秩界，再运行一次吸收将该良序实数码吸收进新源。由序型回收知 $\beta$ 属于提升后的高源，而低秩固定性保证了原乘积泛型 $H$ 与派生实数集 $\mathbb{R}^*[H] = \mathbb{R} \cap P$ 完全不变。
- **最终反证**：由于原反例的 Jensen 层号与序数参数属于 $P$（从而小于 $\beta$），它们在高度提升后的派生模型中具有精确原像；由相对 Jensen 层级的递归唯一性，派生模型中对应层分离出的收益集在背景坍塌下恰好就是原反例收益集。根据固定参数决定性，派生模型中存在获胜策略；通过全体有限局面的规范自然数编码将该策略编码为一个实数 $\sigma \in \mathbb{R}^*[H] = \mathbb{R} \cap P$，再将 $\Delta_0$ 获胜条件沿初等嵌入传回原模型，即得到原模型 $L(\mathbb{R})$ 中该反例博弈的获胜策略，完成反证。

---

## 4. 前提边界与使用方式

- **大基数前提**：当前定理 `wd_lr_ad_l` 使用 **$\mathrm{ZFC}$ + 真类个 Woodin 基数**。[Neeman 定理 8.24](https://www.math.ucla.edu/~ineeman/detLR.pdf/#page=78) 中“$\omega$ 个 Woodin 基数 + 上方一个可测基数”的较弱前提版本，仍需补充测度尾部的复制返回构造，尚未包含在当前实现中。
- **参数固定顺序**：证明采用“先固定反例实数参数 $a$、再选取测试壳并证得该参数下的派生决定性”的直接路线，无需先对所有新生成的参数一次性建立完整派生模型的所有 $\mathrm{AD}$ 实例。

```lean
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LReal
-- 核心定理：YesMetaZFC.SetTheory.LargeCardinal.wd_lr_ad_l
```
