# Woodin $\Omega$-逻辑：秩层语义、非紧致性与集合力迫不变性

[返回模型论总览](../../README.md) · [返回内部模型总览](../Internal/README.md) · [返回平稳塔导览](../../../SetTheory/Stationary/README.md)

本目录（公开汇总入口 [OmegaLogic.lean](../OmegaLogic.lean)，命名空间 `YesMetaZFC.SetTheory.OmegaLogic`）在任意满足相应公理的一阶集合论模型内部形式化 **Woodin $\Omega$-逻辑**的布尔力迫语义、实际泛型判据、内部非紧致性定理、向上集合力迫保持以及**真类个 Woodin 基数下的集合力迫不变性定理（$\Omega$-Forcing Theorem）**。

整套形式化不假定地模型在宿主层良基或内部 $\omega$ 标准：理论 $T$ 与目标句码 $a$ 均为模型内部的指令公式码（允许非标准长度），序数与完备布尔代数量化均在地模型内部进行。

---

## 核心定理速查

| 结论 | 源码入口与声明 | 数学前提与范围说明 |
| --- | --- | --- |
| **秩层满足与布尔力迫 $\Omega$-后承** | [Rank.lean](Rank.lean)：`Ol_rank_d`、`Ol_sentence_d`；[Forcing.lean](Forcing.lean)：`Ol_valid_d`、`ol_force_truth_l` | 在 $\mathrm{ZF}$ 中定义非空累积层 $V_\alpha$ 上的全称满足关系，并以内部完备布尔代数顶元对规范名称的力迫定义 $T \models_\Omega a$。 |
| **实际泛型判据（正则开区间完备化）** | [Generic.lean](Generic.lean)：`Ol_generic_d`、`ol_valid_generic_l`、`ol_generic_valid_l` | 在外部可数的 $\mathrm{ZF}$ 地模型上，通过主正则开区间完备布尔代数证明 `Ol_valid_d` 与“对任意集合偏序的实际泛型扩张保持秩层蕴涵”双向等价。 |
| **$\Omega$-后承的内部非紧致性定理** | [Noncompactness.lean](Noncompactness.lean)：`Ol_noncompact_d`、`ol_noncompact_l` | 仅需地模型满足纯 **$\mathrm{ZF}$**（无需选择公理或外部可数性），证明存在在 $V_{\omega+\omega}$ 中成立的内部理论 $T$ 与极限层闭句 $a$，使 $T \models_\Omega a$，而 $T$ 的任意内部有限子集 $S$ 均满足 $S \not\models_\Omega a$。 |
| **向上集合力迫保持** | [Preservation.lean](Preservation.lean)：`ol_valid_forces_l`、`ol_valid_extension_l` | 在任意 **$\mathrm{ZF}$** 地模型中，若 $T \models_\Omega a$，则任意集合偏序的每个非零条件均迫使 $\check{T} \models_\Omega \check{a}$，且每个实际泛型扩张均满足同一 $\Omega$-后承。 |
| **真类 Woodin 基数下的 $\Omega$-力迫不变性定理** | [ForcingTheorem.lean](ForcingTheorem.lean)：`ol_from_forces_l`、`ol_forcing_l` | 在满足 **$\mathrm{ZFC}$ + 内部存在真类个 Woodin 基数**（`Wd_proper_d`）的任意模型中，若某集合偏序的正条件迫使 $\check{T} \models_\Omega \check{a}$，则地模型已满足 $T \models_\Omega a$；从而每个集合泛型扩张与地模型对同一 $\Omega$-后承给出完全一致的判定。 |

---

## 模块职责与证明脉络

### 1. 秩层满足关系、布尔力迫语义与泛型判据

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Rank.lean](Rank.lean) | 定义累积层 $V_\alpha$ 诱导隶属结构上的理论满足 `Ol_rank_d I ω α T` 与单句满足 `Ol_sentence_d I ω α a`（对赋值空间 $V_\alpha^\omega$ 取全称闭包），证明与内部公式表满足关系 `Smodels_d` / `Satisfies_d` 的精确等价（`ol_rank_codes_l`、`ol_sentence_codes_l`）。 |
| [Forcing.lean](Forcing.lean) | 定义规范地参数名称上的力迫谓词 `Ol_force_d` 与力迫真值对应 `ol_force_truth_l`；以一阶公式定义布尔力迫 $\Omega$-有效性 `Ol_valid_d I ω T a`：对模型内任意完备布尔代数 $(B, R, z)$、任意序数 $\alpha$ 及非零顶元 $p \in B$，若 $p$ 迫使 $V_{\check{\alpha}} \models \check{T}$，则 $p$ 迫使 $V_{\check{\alpha}} \models \check{a}$。 |
| [Generic.lean](Generic.lean) | 建立可数 $\mathrm{ZF}$ 地模型上的实际泛型语义 `Ol_generic_d`：给定任意条件偏序的泛型扩张中 $V_{j(\alpha)} \models j(T)$，抽取力迫该前提的条件 $p$，在其生成的正则开完备布尔代数主区间 $A = \mathrm{RO}(B)\upharpoonright C$ 上将条件力迫化归为顶元力迫，证得 `ol_valid_generic_l` 与 `ol_generic_valid_l`。 |

### 2. $\Omega$-后承的内部非紧致性（纯 $\mathrm{ZF}$）

非紧致性反例完全在地模型内部构造，最终通过可数初等环境反射（`FirstOrderSemantics.countable_env_l`）消去外部可数性假设：

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [FiniteTail.lean](FiniteTail.lean) | 在内部公式码上编码“自第 $n$ 个有限后继起成立”的尾段控制与高度比较。 |
| [Eventual.lean](Eventual.lean) | 定义层高 $\beta+1$（以 $\omega$ 为最大极限序数）上的最终理论谓词 `Ol_event_d`；在 $V_{\omega+\omega}$ 真句子中分离出内部理论 $T$（`ol_event_theory_l`），证明一方面任意泛型扩张中满足 $j(T)$ 的秩层必为极限层（`ol_tail_limit_l`），另一方面 $T$ 的任意内部有限片段 $S$ 均在某个后继层 $V_{\omega+n+1}$ 中成立（`ol_event_fragment_rank_l`）。 |
| [LimitSentence.lean](LimitSentence.lean) | 用五条固定内部指令显式构造表达“无最大隶属元素”的闭句码 $a$（`ol_limit_code_l`），证明其在非空秩层 $V_\alpha$ 中成立当且仅当 $\alpha$ 为极限序数（`ol_limit_sentence_l`），且沿规范地嵌入保持同一指令结构（`ol_limit_code_image_l`）。 |
| [Noncompactness.lean](Noncompactness.lean) | 正向由 `ol_event_valid_countable_l` 证得 $T \models_\Omega a$；反向对任意内部有限子集 $S \subseteq T$，在平凡二元完备布尔代数（`Boolean/Trivial`）上读出后继层反例证得 $\neg \mathrm{Ol\_valid\_d}\;S\;a$，并由初等转移给出任意 $\mathrm{ZF}$ 模型上的 **`ol_noncompact_l`**。 |

### 3. 向上保持、全平稳塔坍塌与真类 Woodin 基数下的力迫不变性

| 模块 | 核心数学内容与接口 |
| --- | --- |
| [Preservation.lean](Preservation.lean) | 利用无新序数定理将二次扩张检验的秩指标拉回地模型，通过二步合成扩张同构（`two_step_extension_over_l`）转移秩层满足并调用地面 $\Omega$-有效性，再反射到可数初等模型证明任意正条件力迫保持 **`ol_valid_forces_l`** 及实际扩张保持 **`ol_valid_extension_l`**。 |
| [Counterexample.lean](Counterexample.lean) | 将泛型反例 `Ol_bad_generic_d` 编码为地模型内部的一阶反例存在句 `Ol_counterexample_d`（同一偏序中存在共同正加强 $r \le p, q$，使 $p$ 迫使前提秩满足而 $q$ 迫使结论失败）。 |
| [RankImage.lean](RankImage.lean) & [SmallExtension.lean](SmallExtension.lean) | 证明小偏序泛型限制在地面强不可达初段 $V_\kappa$ 上的名字商在全扩张中呈示为实际秩层，使原生秩模型与外层地模型给出完全一致的 $\Omega$-秩层真值（`ol_small_extension_l`）。 |
| [RankCounterexample.lean](RankCounterexample.lean) | 建立小力迫反例在强不可达秩初段 $V_\kappa$ 中的有界公式读取 `ol_local_counterexample_l` 与反向恢复 `ol_local_counterexample_up_l`，使反例断言化归为参数位于 $V_\kappa$ 的 $\Delta_0$ 相对化公式 `ol_cut_body_m`。 |
| [ForcingTheorem.lean](ForcingTheorem.lean) | **`ol_from_forces_l`** / **`ol_forcing_l`**：设地模型反例与原偏序 $Q$ 均落入某秩层 $V_\beta$，取上方不可达 $\kappa < \delta$（其中 $\delta$ 为 Woodin 基数）。在高度 $\delta$ 的全平稳塔 $\mathbb{P}_{<\delta}$ 中选取吸收原偏序泛型的条件（`ft_absorb_l`），结合 Woodin 高度全塔传递坍塌 [`Stationary/FullWoodin.fe_woodin_p_l`](../../../SetTheory/Stationary/FullWoodin.lean) 将不可达截段 $V_\kappa$ 上的有界反例沿塔初等嵌入与坍塌传输至塔扩张（固定 $\omega, T, a \in \mathcal{P}(V_\omega)$），而塔扩张同构于先对 $Q$ 力迫再取商泛型的两步扩张（已由 `ol_valid_extension_l` 保持 $\Omega$-有效），导出矛盾。 |
