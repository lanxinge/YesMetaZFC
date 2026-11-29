# 弱齐性力迫（Weakly Homogeneous Forcing）与 $\mathrm{OD}/\mathrm{HOD}$ 比较

[返回力迫功能目录](../INDEX.md) · [返回内模型总览](../../../SetTheory/InnerModel/README.md)

本目录在纯 $\mathrm{ZF}$ 背景下形式化弱齐性力迫（weakly homogeneous forcing）的自同构对称性定理，并结合 [`SetTheory/InnerModel/HOD/Presentation.lean`](../../../SetTheory/InnerModel/HOD/Presentation.lean) 的序数良基关系呈现，证明泛型扩张的 $\mathrm{HOD}$ 包含于地模型 $\mathrm{HOD}$ 的规范嵌入像。

---

## 核心定理与证明脉络（[HOD.lean](HOD.lean)）

设地模型 $\mathcal{M} \models \mathrm{ZF}$，内部力迫条件预序为 $(B, R, z)$，$U$ 为 $\mathcal{M}$-泛型滤子，$e : \mathcal{M} \hookrightarrow \mathcal{M}[U]$ 为由规范名称 $\check{x}$ 诱导的地模型初等/隶属满嵌入：

1. **弱齐性与地模型参数公式的顶条件判定**：
   - 若偏序 $(B, R, z)$ 满足**弱齐性**（对任意两个正条件 $p, q$，存在偏序自同构 $\pi$ 使得 $\pi(p)$ 与 $q$ 相容），则对于任何仅含规范名称参数 $\check{x}_1, \dots, \check{x}_n$ 的一阶公式 $\varphi$，其力迫关系在所有正条件上具有一致性：一旦 $\varphi(\check{x}_1, \dots, \check{x}_n)$ 在泛型扩张 $\mathcal{M}[U]$ 中成立，它就必定被顶条件全局迫使。
2. **扩张中 $\mathrm{OD}$ 序数关系的旧集合恢复（`whom_od_ordinal_subset_l`）**：
   - 由于泛型扩张不增加新序数（[Ground/Ordinals.lean](../Ground/Ordinals.lean)：`check_map_ordinals_l`），若力迫偏序呈现 $(B, R, z)$ 本身在地模型中属于 $\mathrm{OD}$（或 $\mathrm{OD}[A]$），则扩张 $\mathcal{M}[U]$ 中任何属于 $\mathrm{OD}^{\mathcal{M}[U]}$（或 $\mathrm{OD}[e(A)]^{\mathcal{M}[U]}$）的有界序数子集或序数二元关系，其原像在地模型 $\mathcal{M}$ 中同样可由顶条件力迫公式加序数参数唯一定义，因而属于地模型的 $\mathrm{OD}^{\mathcal{M}}$（或 $\mathrm{OD}[A]^{\mathcal{M}}$），进而属于 $\mathrm{HOD}^{\mathcal{M}}$（或 $\mathrm{HOD}[A]^{\mathcal{M}}$）。
3. **关系坍塌还原与 $\mathrm{HOD}$ 包含定理**：
   - 对扩张中的任意对象 $y \in \mathrm{HOD}^{\mathcal{M}[U]}$（或 $\mathrm{HOD}[e(A)]^{\mathcal{M}[U]}$），在扩张内部调用 `hb_presentation_l` 将其传递闭包 $\mathrm{TC}(\{y\})$ 呈现为某个有界序数定义码集上的 $\mathrm{OD}$ 良基关系 $(D, E)$。
   - 由第 2 步将该序数关系拉回地模型，得到地模型 $\mathrm{HOD}^{\mathcal{M}}$（或 $\mathrm{HOD}[A]^{\mathcal{M}}$）内部的良基关系 $(D_0, E_0)$；在地模型 $\mathrm{HOD}$ 内部对其执行通用良基关系坍塌（`wc_collapse_l`），再由规范嵌入 $e$ 保持坍塌唯一性，证得 $y \in e[\mathrm{HOD}^{\mathcal{M}}]$。

| 公开定理声明 | 前提与结论（背景仅需 $\mathrm{ZF}$） |
| --- | --- |
| **`whom_hod_comparison_l`** | 若 $(B, R, z)$ 弱齐性且 $B, R, z \in \mathrm{OD}^{\mathcal{M}}$，则 $\mathrm{HOD}^{\mathcal{M}[U]} \subseteq e[\mathrm{HOD}^{\mathcal{M}}]$。 |
| **`whom_hb_comparison_l`** | 若 $(B, R, z)$ 弱齐性且 $B, R, z \in \mathrm{OD}[A]^{\mathcal{M}}$，则 $\mathrm{HOD}^{\mathcal{M}[U]}[e(A)] \subseteq e[\mathrm{HOD}^{\mathcal{M}}[A]]$。 |
| **[Cohen/HOD.lean](../Applications/Cohen/HOD.lean)：`cohen_hod_comparison_l`** | 对任意内部序数添加量 $\kappa$ 的 Cohen 力迫 $\mathrm{Add}(\omega, \kappa)$ 自动验证坐标翻转自同构弱齐性与 $\mathrm{OD}$ 呈现，直接给出 $\mathrm{HOD}^{\mathcal{M}[U]} \subseteq e[\mathrm{HOD}^{\mathcal{M}}]$。 |
