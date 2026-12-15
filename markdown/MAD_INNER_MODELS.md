# MAD 论文所需的内模型论　证明与移植入口

对应 Haoxuan Ye，*Cardinal Conditions for MAD Families with Pseudocompact Hyperspaces*，2026 年 12 月 8 日稿，定义 1.1、推论 1.5、引理 7.2、第 9 节及文献 [12]–[14]。本组笔记把内模型输入还原到论文中实际消费它们的位置。$P$ 表示存在具有所述超空间性质的无限 MAD 族，$P_{\mathfrak c}$ 还要求大小为连续统。

**建议先走哪一条。** 对无可测内模型的 $P_{\mathfrak c}$ 分支，先做 Dodd–Jensen 覆盖，再用[奇异前驱的短列表](DJ_SINGULAR_LISTS.md)，在正则前驱处用 §3.1。这样可把 Mitchell–Steel 的工作留给原文引理 9.3 和无 Woodin 内模型分支。短列表是本次的新推导，尚待核实其底层闭包和截面计数。若改用文献成品，按 §4 接原文路线即可。

## 阅读顺序与结论边界

| 问题 | 证明入口 | 当前地位 |
|---|---|---|
| 怎样把真类内模型见证落实为一个集合参数 | [序数关系与秩截面](INNER_MODEL_RANK_CODE.md) | 对可测取含测度的传递集，对 Woodin 保留 $V_{\Delta+1}$ |
| 如何给最小反例选一个同时能做良基性论证的壳 | [覆盖主文 §§2–4](DJ_COVERING.md) | 已有 `missing_hull_l`。预置两个对象和双向搬运为纸面推导 |
| $H_\delta^K$ 有小传递底集时怎么办 | [固定谓词提升](DJ_PREDICATE_LIFT.md) | 从工作区的 `predicate_hull_l` 等继续，写到生成覆盖矛盾 |
| 没有小底集时如何越过临界点 | [单测度鼠的提升](DJ_MOUSE_LIFT.md) | 新推导。用全体同高候选，先截断临界列再取高层商 |
| 如何识别早期候选 | [有限项图 §§2–6](DJ_EM_DIAGRAM.md) | 新推导。最关键的是低序数返回和两次局部比较 |
| 如何得到一份属于 $K$ 的集合 | [低序数求值表](DJ_SHIFT_TABLE.md) | 只输出低关系，使用 `ambient_l` 与 `low_l` |
| 无可测内模型时能否在奇异前驱处直接制表 | [从首次共尾到弱方阵](DJ_SINGULAR_LISTS.md) | 新推导。先定低级闭包，再按所需计算轨迹的最短长度稀疏化，计数积点截面 |
| 没有 Woodin 内模型时怎样得到方阵 | [弱覆盖与短方阵](MS_SQUARE.md) | 本文给出弱覆盖到应用的推导。Jensen–Steel 与 Schimmerling–Zeman 的深层输入仍属文献定理 |
| 怎样喂给论文的排程 | 本篇 §§1–5 | 计数、正则前驱列表和分情形收尾 |

“已有”指当前源码中有对应声明。“纸面推导”指文中写出了证明，但这些新增步骤没有 Lean 核验。特别是有限项图的论证属于待检验的新方案，不能把这几篇笔记当作已经完成形式化的证明。下一轮最应优先检验的是[低返回与限制](DJ_EM_DIAGRAM.md)及[高层返回运算的保持](DJ_MOUSE_LIFT.md)。

## 1　论文在可测基数分支实际用了多少覆盖

令 $W$ 是同一背景 $V$ 中的传递真类内模型，含全部序数、满足 ZFC 和 GCH。以下只用
$$
 \forall x\subseteq{\rm Ord}\quad |x|^V=\aleph_0
 \ \Longrightarrow\
 \exists y\in W\quad x\subseteq y,\quad |y|^V\le\aleph_1^V .
 \tag{1}
$$
在无可测基数内模型时，取 $W=K_{\rm DJ}$。[`dj_core_zfc_gch_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreGCH.lean) 已给出模型论部分；[覆盖主文](DJ_COVERING.md)的目标 (C) 在 $\mu=\aleph_1^V$ 处给出式 (1)。原文献中的相应结论是 [Mitchell，Theorem 1.2 及其前段](https://people.clas.ufl.edu/wjm/files/covering.pdf#page=3)。

设 $\rho$ 不可数，$\operatorname{cf}^V\rho>\omega$。记
$$
 k(\rho)=\operatorname{cof}([\rho]^\omega,\subseteq).
$$
这里 $[\rho]^\omega$ 取恰可数无穷的子集。证明 $k(\rho)=\rho$。

**第一步，候选数。** 每个 $\alpha<\rho$ 对应一份真实集合 $\mathcal P^W(\alpha)$。$V$ 的基数在 $W$ 中仍是基数，因为见证塌缩的双射会向上传输。若 $\alpha$ 无限，令 $\xi=|\alpha|^W<\rho$，则
$$
 |\mathcal P^W(\alpha)|^W=(\xi^+)^W\le\rho .
$$
见证单射属于 $W$，在 $V$ 也成立。有限 $\alpha$ 直接计数即可。用 $V$ 的替代与选择合并各行，取
$$
 \mathcal A=\{y:\exists\alpha<\rho\ (y\in\mathcal P^W(\alpha)),\
           \aleph_0\le|y|^V\le\aleph_1^V\}.
$$
有 $|\mathcal A|^V\le\rho$。并不要求 $\mathcal A\in W$。用仓库的 `Im_class_d` 时，从内部幂集向背景的读法是 $y\subseteq\alpha$ 且 $y$ 属于该类，用类的定义式在 $\mathcal P^V(\rho)$ 上分离即可。

**第二步，细化每个候选。** 若 $|y|^V=\aleph_0$，取单元素族 $\{y\}$。若 $|y|^V=\aleph_1$，在 $V$ 中取双射 $e_y:\omega_1\to y$，取 $\{e_y[\xi]:\omega\le\xi<\omega_1\}$。任意可数无穷子集的逆像都被某个 $\xi<\omega_1$ 严格界住，故此族在 $[y]^\omega$ 中共尾。选择这些图的地方是 $V$，不用 $(\omega_1)^W=\omega_1^V$。

**第三步，共尾与下界。** 给定 $x\in[\rho]^\omega$，取 $\alpha<\rho$ 使 $x\subseteq\alpha$，用式 (1) 得 $z\in W$，再令 $y=z\cap\alpha\in W$。这样 $y\in\mathcal A$，第二步的一行覆盖 $x$。合并的行数至多 $\rho\cdot\aleph_1=\rho$。反过来，任意共尾族的并等于 $\rho$，因为每一点均可扩成一个可数无穷集。若族大小为 $\xi<\rho$，其并至多 $\xi\cdot\aleph_0<\rho$，矛盾。

**可再削弱的输入。** 上述证明只用“每一行的候选数至多 $\rho$”和式 (1)。在真实实例中由 $W$ 的 GCH 提供前者。没有使用任何后继基数正确性。

## 2　相遇族与极限处的例外

$H_\theta(\rho)$ 表示存在至多 $\rho$ 个可数子集，使每个 $\theta$ 元子集都与其中某个集合有无限交。

若 $\operatorname{cf}\rho>\omega$，对任何 $X\in[\rho]^{\aleph_1}$ 取可数无穷子集，再用 §1 的共尾族。若 $\operatorname{cf}\rho=\omega$，在 $\rho$ 中取共尾的不可数后继基数列 $\rho_n$。对每个 $\rho_n$ 用前一种情形。对 $X\in[\rho]^{\aleph_1}$，若全部 $X\cap\rho_n$ 可数，$X$ 也可数，矛盾。取各族之并即可，大小至多 $\rho$。于是所有 $\rho\ge\aleph_1$ 都有 $H_{\omega_1}(\rho)$。这里没有声称对可数共尾度的 $\rho$ 也有 $k(\rho)=\rho$。

对论文命题 9.1(iii)，任一共尾度为 $\omega_1$ 的极限基数 $\gamma$ 以下都有共尾多个不可数后继基数 $\rho$，每个都满足 $k(\rho)=\rho$。所以该命题的例外集 $E$ 是空集，所求退降单射是空图。无需再为例外点安排互不相交的时段。

## 3　引理 7.2 的真正输入

对 $\lambda>\aleph_1$ 记 $\nu=\lambda^+$。只需在每个极限 $\beta<\nu$ 给出一个至多 $\lambda$ 个短 club 的列表 $\mathcal C_\beta$，使每个 $\operatorname{cf}\gamma=\omega_1$ 的 $\gamma<\nu$ 有一个 club $C\subseteq\gamma$ 满足
$$
 \operatorname{otp} C\le\lambda,\qquad
 \beta\in\operatorname{acc}(C)\ \Longrightarrow\ C\cap\beta\in\mathcal C_\beta .
 \tag{2}
$$
这里“短”指序型上界。列表不必在所有点非空。强方阵取单元素列表，弱方阵取已有各行。

### 3.1　正则前驱直接取行

以下一步可直接接在仓库已有的 Shelah 归纳之后。设 $\lambda$ 正则。由 [`oc_small_ordinals_l`](../YesMetaZFC/SetTheory/Ideal/ClubSquareDirect.lean) 取小共尾度集 $T$，由 [`oc_shelah_filtration_table_l`](../YesMetaZFC/SetTheory/Ideal/ClubFiltrationTable.lean) 取 $G$。对每个 $i<\lambda$，只保留参数 $\chi=\omega_1$ 的一张 [`oc_shelah_candidates_l`](../YesMetaZFC/SetTheory/Ideal/ClubSquareRun.lean) 候选函数 $H_i$。定义
$$
 \mathcal C_\beta=\{H_i(\beta):i<\lambda,\ 
       H_i(\beta)\text{ 是 }\beta\text{ 中的 club 且序型}\le\lambda\}.
$$
它的大小显然至多为 $\lambda$。

给定 $\operatorname{cf}\gamma=\omega_1$，有 $\gamma\in T$。由 [`oc_shelah_ready_l`](../YesMetaZFC/SetTheory/Ideal/ClubSquareInduction.lean) 得一 club $E_\gamma\subseteq\lambda$。沿 $E_\gamma$ 严增连续地取 $\omega_1$ 项，其上确界 $i<\lambda$ 仍属于 $E_\gamma$，且 $\operatorname{cf}i=\omega_1$。按 [`Oc_shelah_ready_d`](../YesMetaZFC/SetTheory/Ideal/ClubSquareAlign.lean)，$C=H_i(\gamma)$ 为 club，并且
$$
 C=\gamma\cap\bigl((D\cap T)\cup\operatorname{acc}(D)\bigr),
 \qquad D=G(\gamma)(i),\quad |D|<\lambda .
$$
将每个积点 $\xi$ 送到 $\operatorname{otp}(D\cap\xi)$，不同积点给出严格递增的秩。故积点至多 $|D|+1$ 个，$|C|<\lambda$，从而 $\operatorname{otp} C<\lambda$。由 [`Oc_shelah_good_d`](../YesMetaZFC/SetTheory/Ideal/ClubSquareGood.lean)，对每个积点 $\beta$，$H_i(\beta)=C\cap\beta$ 仍为 club，且序型不增，所以它通过了列表筛选。得到式 (2)。这一证明无需为所有小共尾度同时挑选一族全局相容的分片。

### 3.2　列表怎样保证截止期

设 $X\subseteq\lambda^+$ 的序型为 $\omega_1$，$\gamma=\sup X$。若末段进入一个 $\lambda$ 长的块且 $\gamma$ 不超过该块的末端，用块内排程。余下情形的块边界在 $\gamma$ 中闭无界。

对每个 $u<v<\lambda^+$ 预选 $[u,v)\hookrightarrow\lambda$。按 $C$ 的枚举把一点编码为它所在间隔的索引和间隔内编码，首点之前另加标签，再用固定配对注入 $\lambda$。当 $\beta\in\operatorname{acc}(C)$ 时，$\beta$ 以下每一点的两端点和索引未变，故
$$
 e_{C\cap\beta}=e_C\!\upharpoonright\beta .
$$
用 $H_{\omega_1}(\lambda)$ 取一个可数表 $h$ 与 $e_C[X]$ 有无限交。选取对应的可数无穷多个原点，它们的上确界低于 $\gamma$。在其上取同时为积点和块边界的 $\beta$，使 $\beta+\lambda<\gamma$。这是两个 club 的交，再往后还可取更大的边界。于是预置的 $e_{C\cap\beta}^{-1}[h]$ 含上述所有原点。每块至多有 $\lambda$ 个列表选择、$\lambda$ 个 $h$、每表可数多个序数初段及每段 $\aleph_1$ 个测试，总数至多 $\lambda$。放在该块内严格晚于 $\beta$ 的预留位置即可。这给出论文要求的“高于表且早于截止点”两个严格不等式。

## 4　Woodin 与可测基数的方向

在仓库中使用 `Im_class_d` 所需的定义性及秩截面，可由[序数关系归约](INNER_MODEL_RANK_CODE.md)实作。

仓库 [`Woodin_d`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean) 采用不可达 $\Delta$ 上的 $A$-strong 刻画。给每个 $A\subseteq V_\Delta$，同一个 $\kappa<\Delta$ 对每个 $\nu<\Delta$ 提供带谓词初等图，保持 $V_\nu$ 上的谓词迹，且 $j(\kappa)>\nu$。可对照 [Welch，定义 4.5、定理 4.6](https://research-information.bris.ac.uk/ws/files/75684898/tutorial4_June2014.pdf#page=23)。原文献若从别的 Woodin 定义进入，仍须证明相应翻译。

在有这种 $\Delta$ 的那个内模型中，任取 $\alpha<\Delta$。用 [`woodin_measurable_above_l`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean) 得到 $\alpha<\kappa<\Delta$ 和该内模型自己的可测性见证。取一次即够。用同一载体、同一嵌入和同一 ZFC 证书，便得到 [`Im_measurable_d`](../YesMetaZFC/SetTheory/InnerModel/MeasurableClass.lean)。若经过两层内模型，用同文件的 `up_l` 合成。没有把内模型的超滤直接当作背景幂集上的超滤。因此
$$
 \text{没有可测基数内模型}\ \Longrightarrow\
 \text{没有 Woodin 内模型}.
$$
原论文从这里使用[弱覆盖和强方阵](MS_SQUARE.md)。若保留较强的无可测内模型假设，则还可使用[奇异前驱的直接构造](DJ_SINGULAR_LISTS.md)。直接构造不能在较弱的无 Woodin 假设下照搬。

## 5　回到推论 1.5

下列 A、B、C、命题 8.1 和命题 9.1 均指原论文的结果，本篇只还原内模型输入及其接法。记 $\tau_0=\aleph_{\omega_1}$。

### 任意高度，无可测基数内模型

| 基数关系 | 使用的结果 | 条件核对 |
|---|---|---|
| $\mathfrak b=\aleph_1<\mathfrak s$ | 命题 9.1 | §2 给出相遇和空例外集，正则前驱用 §3.1，奇异前驱用[直接构造](DJ_SINGULAR_LISTS.md)或 §4 的文献路线 |
| $\mathfrak b=\mathfrak s$ | 定理 A(a) | 不用任何额外相遇假设 |
| $\mathfrak s<\mathfrak b$ | 定理 A(b) | 取 $\theta=\aleph_1$，用 $H_{\omega_1}(\mathfrak s)$ 及论文 §2 的 $\aleph_1<\mathfrak n(\omega^*)$ |
| $\aleph_1<\mathfrak b<\mathfrak s$ | 定理 B | 同取 $\theta=\aleph_1<\mathfrak b$，对每个 $\mathfrak b\le\rho<\mathfrak s$ 使用 §2 |

每行都给出 $P_{\mathfrak c}$，故也给出 $P$。逆否命题是 $\neg P$ 推出存在带可测基数的真类内模型。不能单凭 $\neg P_{\mathfrak c}$ 和 $P_{\mathfrak c}\Rightarrow P$ 推出 $\neg P$。

### $\mathfrak c\le\tau_0^+$，无 Woodin 内模型

对 $\mathfrak s<\tau_0$，若 $\mathfrak s\le\mathfrak b$ 用推论 1.2。若 $\mathfrak b<\mathfrak s\le\tau_0$，$\mathfrak b=\aleph_1$ 时用奇异前驱列表和推论 9.2 的排程，$\mathfrak b>\aleph_1$ 时用命题 3.1(ii) 和定理 B。因此剩下两种端点。

* $\mathfrak s=\tau_0\le\mathfrak b$。因为 $\operatorname{cf}\tau_0=\omega_1<\tau_0$ 而 $\mathfrak b$ 正则，必有 $\tau_0<\mathfrak b$。由连续统上界得 $\mathfrak b=\mathfrak c=\tau_0^+$，用论文文献 [7]。
* $\mathfrak s=\tau_0^+$。此时 $\mathfrak s=\mathfrak c$ 且 $\mathfrak c$ 正则，命题 8.1 给出 $P$。这一行无需推出 $P_{\mathfrak c}$。

取逆否即得所需的 Woodin 内模型下界。这里不用任意高度分支中从可测基数假设推出的 $k(\rho)=\rho$。

## 6　实施范围

优先把 [`CoverPredicateHull.lean`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateHull.lean) 和[固定谓词篇](DJ_PREDICATE_LIFT.md)的首个缺口证明连起来。接着做[有限项图](DJ_EM_DIAGRAM.md)真正困难的限制与比较，落实[高层商](DJ_MOUSE_LIFT.md)和[统一低表](DJ_SHIFT_TABLE.md)。这些文件写的是对现有定义的数学推导。高层图的可迭代性须由真实历史或真初段限制构造，不能在 Lean 声明中无来源地加入一组全称假设。

要保留原论文完整的引理 9.3，还需单独推进强方阵。已有的传输和无贯穿性不会产生一个正确计算后继的 Mitchell–Steel 模型。对接[方阵篇](MS_SQUARE.md)时，不能从只满足命题 9.1 的列表反推引理 9.3。另须注意，当前 [`CoverPredicateHull.lean`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverPredicateHull.lean) 是工作区中的独立模块，[总入口](../YesMetaZFC.lean) 尚未导入它。
