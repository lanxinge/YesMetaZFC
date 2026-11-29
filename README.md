# YesMetaZFC

[中文](README.md) | [English](README.en.md)

**面向集合论与元数学的形式化研究平台（Lean 4）。**

YesMetaZFC 在 Lean 4 中系统发展一阶逻辑、公理集合论与元数学的形式化理论，围绕**对象语言语法、形式推导系统、模型论语义与证明自动化**构建可复用的基础设施。项目仅依赖工具链自带的 `Lean` 与 `Std` 标准库，无任何外部第三方包依赖。

> **通用语义约定**：除特别注明外，仓库中的模型语义定理均对**任意**满足相应公理的一阶隶属结构成立——不要求模型的隶属关系在 Lean 元层（外部）良基，也不假定模型内部的自然数集 $\omega$ 在外部是标准的。序数、有限性、可数性、良序与幂集等概念均在所选模型内部解释。

---

## 核心成果总览

完整的定理入口、形式化假设边界与底层引理索引见 [形式化成果总表（TROPHIES.md）](markdown/TROPHIES.md)。

### 1. ZFC 元数学与一致性

以下结论均在**纯隶属语言**（仅含隶属关系 $\in$、等号 $=$ 与一阶逻辑联结词/量词）的 ZFC 理论 `PureModel.theory` 上完成形式化，形式可证性使用项目标准的一阶 Hilbert 推导核 `Derives`：

| 成果 | 核心入口 | 前提与范围说明 |
| --- | --- | --- |
| **原生小图模型与 ZFC 一致性** | [SmallGraph/ZFC](YesMetaZFC/Model/SmallGraph/ZFC.lean)：`sg_models_zfc`、`zfc_consistent` | 在 Lean 元层通过良基有根小图模双模拟（bisimulation）取商，显式构造出满足完整 ZFC 公理与公理模式的模型，并无条件证明 `PureModel.theory` 一致。 |
| **完备布尔代数上的布尔值 ZFC 模型** | [Boolean/ZFC](YesMetaZFC/Model/Boolean/ZFC.lean)：`bv_models_zfc`、`zfc_consistent` | 对任意完备布尔代数构造小图名称宇宙，核验全部 ZFC 公理与带有限参数的分离/收集模式，并由布尔值可靠性给出另一条 ZFC 一致性证明。 |
| **Rosser 不完备定理（独立句）** | [PureRosserComplete](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserComplete.lean)：`PureRosser.independent` | 在纯隶属语言 ZFC 一致的前提下，显式构造一个具体闭句 $R$，证明 $\mathrm{ZFC} \nvdash R$ 且 $\mathrm{ZFC} \nvdash \neg R$。 |
| **可证明性条件 D1–D3** | [PureProvability](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean)：`necessitation_m`、`distribution_m`、`introspection_m` | 对任意纯隶属语言闭句成立；无需假设理论一致或模型外部标准。 |
| **Löb 定理** | [PureLoeb](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean)：`PureProvability.loeb_axiom_m`、`loeb_m` | 包含对象理论内部的 Löb 公理模式 $\mathrm{ZFC} \vdash \Box(\Box\varphi \to \varphi) \to \Box\varphi$ 以及元层 Löb 推导规则。 |
| **哥德尔第二不完备定理** | [PureSecondIncompleteness](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean)：`PureProvability.second_incompleteness_m` | 若纯隶属语言 ZFC 一致，则它不能证明由可证明性谓词所表达的自身一致性句子 $\mathrm{Con}_{\mathrm{ZFC}}$。 |
| **带参数对角化（不动点引理）** | [PureFixedPoint](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureFixedPoint.lean)：`fixed_point_m` | 支持任意有限自由参数，使用最终纯隶属语言公式自身的完整 AST 编码构造不动点。 |
| **Tarski 真不可定义性定理** | [PureTarski](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean)：`undefinable_syntax_m`、`undefinable_parameters_m` | 句法版以 ZFC 一致为前提；语义版覆盖任意 ZFC 模型与任意有限参数赋值，排除对同一参数上下文中所有纯开放公式都正确的真谓词。 |

---

### 2. 力迫法、CH 独立性与支撑迭代

详见 [力迫模块导览](YesMetaZFC/Model/Forcing/README.md)、[功能目录与阅读顺序](YesMetaZFC/Model/Forcing/INDEX.md) 以及 [支撑迭代专题说明](YesMetaZFC/Model/Forcing/ITERATION.md)。

- **地模型内部名称与泛型扩张**：在任意满足 $\mathrm{ZF}$ / $\mathrm{ZFC}$ 的地模型（允许外部非良基）中定义内部名称与带条件双模拟，构造同 universe 层级的名称泛型商模型，证明完整的一阶力迫真值定理（`forcing_truth_l`）以及 $\mathrm{ZF}$ / $\mathrm{ZFC}$ 公理与公理模式保持定理（`preserves_zf_l`、`preserves_zfc_l`）。
- **连续统假设（CH）的双侧独立性**：
  - **$\mathrm{ZFC} + \neg\mathrm{CH}$ 模型**：实现参数化 Cohen 力迫 $\mathrm{Add}(\omega, \kappa)$，在保持地模型所有无限基数的同时添加 $\kappa$ 个互异新实数；取 $\kappa = \omega_2$ 给出满足 $\mathrm{ZFC} + \neg\mathrm{CH}$ 的泛型扩张（`not_ch_extension_l`、`not_ch_model_l`）。
  - **$\mathrm{ZFC} + \mathrm{CH}$ 模型**：通过可数部分函数构成的内部可数闭坍缩力迫，在不添加新实数的前提下将实数集坍缩至 $\omega_1$，构造满足 $\mathrm{ZFC} + \mathrm{CH}$ 的模型（`ch_extension_l`、`ch_model_l`）。
  - **一阶推导核中的双侧不可证**：结合原生小图模型的可数初等子模型与上述两种力迫扩张，在一阶推导核 `Derives` 中无额外假设地证明 **$\mathrm{CH}$ 与 $\neg\mathrm{CH}$ 在 ZFC 中均不可证**（[Forcing/CHIndependence](YesMetaZFC/Model/Forcing/Applications/Continuum/Independence.lean)：`ch_independent_l`、`ch_consistency_l`）。
- **两步力迫与超限支撑迭代**：
  - 实现两步迭代的泛型滤子双向分解、名称转换与双重求值摊平同构（`two_step_iso_l`）。
  - 在 $\mathrm{ZF}$ 内按任意内部序数长度超限递归构造**有限支撑**与**可数支撑**力迫迭代系统（`row_iteration_l`）。
  - **保持性定理**：证明有限支撑迭代保持可数链条件（CCC，`row_iteration_ccc_exists_l`）；建立完整的内部初等子模型提升 $N[G] \prec H(\chi)[G]$、二步主条件分解与极限主前缀融合，证明**可数支撑迭代保持 Properness**（`row_iteration_proper_l`）与**可数闭性质**（`row_iteration_closed_l`），并自动导出扩张对 $\omega_1$、可数性反射、旧集合可数覆盖及 $\omega$-共尾性的保持。

---

### 3. 内模型、可容许递归与 HOD

详见 [内模型进度与接口导览](YesMetaZFC/SetTheory/InnerModel/README.md)。

| 研究方向 | 已实现的核心结论 |
| --- | --- |
| **Jensen $J$ 层级与可构造宇宙 $L$** | 在 $\mathrm{KPi}$（$\mathrm{KP}$ + 完整公式成员归纳）下构造 rudimentary 闭包、$J_\alpha$ 层级与并类模型 $L \models \mathrm{KP} + V=L$；在 $\mathrm{ZF}$ 背景下证明同一内模型 $L$ 满足 **$\mathrm{ZFC} + \mathrm{GCH}$**（`l_model_gch_l`）。 |
| **局部 $\Sigma_1$ 良序与 $\Sigma_1$ 凝聚** | 构造统一的局部 $\Sigma_1$ / $\Delta_1$ Jensen 良序公式，在每个非空 $J_\alpha$ 层内无需可容许性假设即可定义全局良序的初段（`jh_order_model_l`）；证明任意 $\Sigma_1$ 初等子结构坍缩为唯一 $J_\beta$ 层并给出高度界（`jc_bounded_condensation_l`）。 |
| **集合计算与 C 风格 DSL** | 提供 `setfn!` 宏编写集合程序，支持 $\Delta_0$ 公式判定与 $\Sigma_1$ 见证验证的双向编译；在 $\mathrm{KPi} + V=L$ 下证明 $\Delta_1$ 可定义关系与总 $J$-搜索布尔程序等价（`cd_equiv_l`）。 |
| **相对构造与规范 $L(\mathbb{R})$** | 在 $\mathrm{ZF}$ 下以 $\mathrm{TC}(\{\mathbb{R}\})$ 为起层构造相对 Jensen 层级，证明所得规范内模型 $L(\mathbb{R})$ 满足完整 $\mathrm{ZF}$ 并保留全部序数与实数（`lr_model_zf_l`）。 |
| **$\mathrm{OD}$ 与 $\mathrm{HOD}$ 及其参数化** | 在 $\mathrm{ZF}$ 下建立内部累积层满足关系、规范序数编码与 $\mathrm{OD}$ / $\mathrm{HOD}$ 的 $\Sigma_2$ 定义，构造 $\mathrm{OD}$ 全局良序；证明 $\mathrm{HOD}[A] \models \mathrm{ZFC}$（以整集 $A$ 为固定参数）且 $\mathrm{HOD}(A) \models \mathrm{ZF}$（允许 $A$ 的内部有限序列为参数）。 |
| **弱齐性力迫下的 $\mathrm{HOD}$ 比较** | 在 $\mathrm{ZF}$ 下证明：若力迫偏序呈现属于 $\mathrm{OD}$（或 $\mathrm{OD}[A]$）且满足弱齐性，则泛型扩张的 $\mathrm{HOD}$ 包含于地模型 $\mathrm{HOD}$ 的嵌入像（$\mathrm{HOD}^{M[G]} \subseteq e[\mathrm{HOD}^M]$，`whom_hod_comparison_l`），并给出 Cohen 力迫的直接实例。 |

---

### 4. 大基数与 $L(\mathbb{R})$ 中的决定性公理（AD）

主定理入口：[`wd_lr_ad_l`](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean)

> **定理**：任意满足 $\mathrm{ZFC}$ 且内部存在真类个 Woodin 基数的模型，其规范内模型 $L(\mathbb{R})$ 满足决定性公理（$\mathrm{AD}$）。

证明沿 Neeman 的迭代树与辅助博弈路线展开，全部对象（扩展器、超幂、迭代树、公式编码、博弈与策略）均在背景模型内部构造：
1. **扩展器与内部超幂**：从 Woodin 基数导出可测基数无界性、有限支撑短扩展器系统、内部约化幂的 Łoś 定理及直接极限的良基性。
2. **迭代树与复制返回**：建立迭代树的跨模型两步复制、完整 $P_n$ 前驱历史及 nice $\omega$-树向原秩层的初等返回定理（Neeman Theorem 2.3）与 $\omega_1$-弱可迭代性（Corollary 2.4）。
3. **弹性类型、辅助闭博弈与双树决定性**：在后继秩层 $V_{\nu+1}$ 内编码 $V_\nu$ 的满足关系与弹性类型（elastic types）的一步伸展；构造三阶段辅助闭博弈并应用 Gale–Stewart 闭博弈决定性，导出坍缩力迫 $\mathrm{Col}(\omega,\delta)$ 下的双树决定性与胜策秩。
4. **实数吸收与高度提升反证**：通过迭代树同时吸收实数与稠密任务，利用备用 Woodin 基数吸收良序编码以提升实现高度，最终将最小反例收益与规范策略实数下传至同一较低 Jensen 层导出矛盾。

详见 [大基数模块导览](YesMetaZFC/SetTheory/LargeCardinal/README.md) 与 [$L(\mathbb{R}) \models \mathrm{AD}$ 数学说明](markdown/LR_AD.md)。

---

### 5. 描述集合论与算术子库

#### 描述集合论基础（[YesMetaZFC/SetTheory/Descriptive.lean](YesMetaZFC/SetTheory/Descriptive.lean)）
除闭博弈决定性使用 $\mathrm{ZFC}$ 外，以下描述集合论核心理论均在**纯 $\mathrm{ZF}$**（不假设选择公理或可数选择 $\mathrm{AC}_\omega$，不假定 $\omega_1$ 正则）下于任意模型内部完成形式化：
- **Baire 与 Cantor 空间拓扑**：构造内部 Baire 空间 $\omega^\omega$ 与 Cantor 空间 $2^\omega$、可数开闭基、前缀超度量与空间内部完备性；证明 Hausdorff 分离性、无孤立点、Cantor 空间的紧致性及与 $\mathcal{P}(\omega)$ 的等势双射；建立闭集与规范无死节点前缀树树体的双向等价（仅需 $\mathrm{KP}$）。
- **Borel 编码与 Borel 秩**（[Borel/Universe](YesMetaZFC/SetTheory/Descriptive/Borel/Universe.lean)、[Topology/BorelRank](YesMetaZFC/SetTheory/Descriptive/Topology/BorelRank.lean)）：以内部良基带标签前缀树定义 Borel 码，构造唯一求值、基本柱集、补集、给定内部码族的可数并及子空间限制；区分码树根秩与有码 Borel 集的标准可数秩（$\Sigma^0_1/\Pi^0_1$ 对应开/闭集，$\Sigma^0_2$ 对应 $F_\sigma$，补集保秩，子空间限制不增秩）。
- **解析集、Suslin 定理与完美集定理**（[Topology/Analytic](YesMetaZFC/SetTheory/Descriptive/Topology/Analytic.lean)）：按 Borel 关系的 Baire 投影定义解析集（$\Sigma^1_1$），证明闭集/闭树投影正规形；在 $\mathrm{ZF}$ 中构造不交解析集的 Borel 分离码，证明 **Suslin 定理**（$\Delta^1_1 = \mathrm{Borel}$，含解析子空间上的相对版本）以及**完美集定理**（每个内部解析集或有码 Borel 集要么内部可数，要么包含非空、闭且无孤立点的完美子集）。
- **射影层级与严格分层**（[Topology/Projective](YesMetaZFC/SetTheory/Descriptive/Topology/Projective.lean)）：沿模型自身的 $\omega$（含非标准层号）构造 $\Sigma^1_n, \Pi^1_n, \Delta^1_n$ 编码与层次图，支持补、量词合并、升层、连续逆像与布尔运算；构造各正射影层的通用集，并用对角法在 $\mathrm{ZF}$ 中证明每层严格增长（$\Sigma^1_n \setminus \Pi^1_n \neq \emptyset$，$\Delta^1_n \subsetneq \Delta^1_{n+1}$）。
- **无限博弈**（[Game/ClosedDeterminacy](YesMetaZFC/SetTheory/Descriptive/Game/ClosedDeterminacy.lean)）：在 $\mathrm{ZFC}$ 中证明任意集合字母表上的 Gale–Stewart 闭博弈决定性定理。

#### 算术理论与轻量策略
- **独立算术子库**：提供 Robinson 算术 $\mathrm{Q}$、Peano 算术 $\mathrm{PA}$ 与二阶算术 $\mathrm{Z}_2$ 的公理模式、形式推导、内部有限序列编码，以及原始递归程序的可证总性与表示定理。入口为 `YesMetaZFC.Logic.Arithmetic` 与 `YesMetaZFC.Model.Arithmetic`，详见 [算术子库状态与接口](markdown/ARITHMETIC_STATUS.md)。
- **轻量推导策略**：入口为 `YesMetaZFC.Tactic`，提供一阶命题演算推导（`derive_prop`）、自由变量闭合性核验、理论包含与有限公理基装配等轻量自动化工具（原通用搜索证明器已独立归档，见 [策略拆分说明](markdown/PROVER_SPLIT.md)）。

---

## 文档与架构导航

除各代码目录内的 `README.md` 外，全局架构、工程规范与专题设计文档集中存放在 [`markdown/`](markdown/) 目录下：

| 你想了解或进行的工作 | 推荐阅读入口 |
| --- | --- |
| 查阅已形式化的核心定理、代码声明位置与数学前提 | [TROPHIES.md](markdown/TROPHIES.md) |
| 了解通用模型论底座、小图模型、布尔值模型与内部满足关系 | [YesMetaZFC/Model/README.md](YesMetaZFC/Model/README.md) |
| 了解力迫法、CH 独立性、Proper 力迫与超限支撑迭代 | [Forcing/README.md](YesMetaZFC/Model/Forcing/README.md) · [INDEX.md](YesMetaZFC/Model/Forcing/INDEX.md) · [ITERATION.md](YesMetaZFC/Model/Forcing/ITERATION.md) |
| 了解 Jensen $J/L$、集合计算 DSL、$\mathrm{OD}/\mathrm{HOD}$ 与力迫比较 | [InnerModel/README.md](YesMetaZFC/SetTheory/InnerModel/README.md) |
| 了解 Woodin 基数、迭代树、辅助博弈与 $L(\mathbb{R}) \models \mathrm{AD}$ | [LargeCardinal/README.md](YesMetaZFC/SetTheory/LargeCardinal/README.md) · [LR_AD.md](markdown/LR_AD.md) |
| 了解自然数证明证书、AST 自身编码（Quotation）与证明检查器 | [NAT_DECODING.md](markdown/NAT_DECODING.md) |
| 查阅 ZFL 证明下降的纸面推演、临界切与计算提取边界 | [ZFL_DESCENT.md](markdown/ZFL_DESCENT.md) |
| 了解定义消元、内部递归、阶段扩张与 119 条有限基公理核验 | [ELIMINATION.md](markdown/ELIMINATION.md) · [UNIFIED_VERIFICATION.md](markdown/UNIFIED_VERIFICATION.md) |
| 了解公共证明接口复用、性能诊断与代码组织规范 | [ENGINEERING.md](markdown/ENGINEERING.md) · [AGENTS.md](markdown/AGENTS.md) · [ProofNaming.md](markdown/ProofNaming.md) |

---

## 环境配置、构建与缓存

本项目固定使用 **Lean 4.33.1** 工具链（见 [lean-toolchain](lean-toolchain)）。

### 1. 获取预编译缓存（推荐）

CI 为 Linux（x86-64 / ARM64）、Windows（x86-64）和 macOS（Intel / Apple Silicon）构建并发布按提交匹配的编译缓存。安装好 Lean 工具链与 Python 3.11+ 后，在项目根目录运行：

```bash
# 下载编辑与证明开发所需的 olean 缓存
python scripts/lean_cache.py get

# 如需同时包含原生对象文件与静态/动态库：
python scripts/lean_cache.py get --kind full
```

关于支持平台、离线恢复与校验机制的详细说明见 [CACHE.md](markdown/CACHE.md)，环境恢复指南见 [RESTORE.md](markdown/RESTORE.md)。

### 2. 本地构建与全源检查

```bash
# 构建默认入口（任何 warning 均会报错失败）
lake --wfail build

# 全源检查：覆盖所有独立模块（需要 Python 3.11+）
python scripts/lean_cache.py build
# 或使用 shell 包装脚本：
bash scripts/check-all.sh
```

如需同时编译并验证原生目标与库，可运行 `bash scripts/check-all.sh --native`（或 `python scripts/lean_cache.py build --native`）。

---

## 许可证

本项目的原创代码与随附文档采用 [Apache License 2.0](LICENSE) 许可，署名信息见 [NOTICE](NOTICE)。第三方材料如有单独声明，仍遵循其原有许可证。
