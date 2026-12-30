# 不调用完整派生模型定理的第二个证明

[主证明](LAR_AD_PLUS.md) · [下传定理 D](LAR_AD_PLUS_TRANSFER.md) · [局部测试定理 T](LAR_AD_PLUS_TREES.md)

本篇沿仓库的正负查询树做另一项推导。在第一条路线中，较大的模型满足整个 $\mathrm{AD}^+$。这里每次只为选中的一个实数集建立较大的 AD 模型，在其中取得需要的码和胜策。段落次序为 B1 至 B5、B6 与 S0、K 与 O、B7 至 B8。主要中间结果是**带实数及泛 Baire 参数的 $\Sigma_1$ 见证选取**。

**Lean 入口。** [`wd_ub_lar_ad_plus_dc_d`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LRealPlus.lean) 实现了这条路线。原 AD⁺ 推导保留为 `wd_ub_lar_ad_plus_d`。最后一步只用 [ZF 中的内部提升](LAR_AD_PLUS.md#61-完整的依赖选择与实数着法的障碍) 加入完整 DC。证明使用逐坐标坍缩树和上方可测基数给出的支撑界。下文某些独立引理的纸面范围更广，详见[形式化对照表](LAR_AD_PLUS.md#7-第二条路线的形式化)。

## 1. 参数和外部输入

沿用 [主证明第 1 节](LAR_AD_PLUS.md#1-定理及证明边界) 的 $B,\eta,\lambda,\kappa$。全篇
$$
 \Gamma=\mathrm{UB}_\lambda,\qquad A\in\Gamma,\qquad C=L(A,B).
$$
$\Gamma$ 只要求对大小 $<\lambda$ 的所有力迫有同一对互补树。$\Gamma$ 对补集、连续原像和可数标记并封闭。最后一条可把各组正负树用首位标签分别相加，或由定理 T 对可数并应用 Baire 性质。$\Gamma$ 不要求属于 $C$。

采用以下结果。

1. [主证明的引理 M 及其模型构造](LAR_AD_PLUS.md#3-从已形式化的吸收论证提取一组模型)，另用不作测度尾迭代的原前缀吸收。后者在第 3 节展开。二者均不依赖派生模型定理 W。
2. 仓库的[双树决定性 `td_determinacy_l`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/TwinTreeOutward.lean#L722)。特别地，$\Gamma$ 中每个实数集在 $V$ 中决定。取着法集 $\omega$、Woodin 基数 $\delta_0$ 和相应的互补树即可，因为 $\operatorname{Col}(\omega,\delta_0)$ 的大小 $<\lambda$。
3. [技术篇 S0](LAR_AD_PLUS_SEMISCALE.md) 证明每个 $\Gamma$ 集有比较关系也在 $\Gamma$ 内的半尺度。该篇使用[局部稳定化 E1](LAR_AD_PLUS_EXPLORATION.md#1-可以只检查一个有界阶段)和 Woodin 高度的可数平稳塔定理。E1 只依赖 T 和第 2 项。若允许直接引用完整尺度定理，则 [Schlutzenberg–Steel 定理 1.1、1.2](https://arxiv.org/pdf/2406.02727#page=1) 给出相同输入，不需阅读平稳塔构造。
4. [技术篇 K](LAR_AD_PLUS_PARTITION.md) 从单谓词模型中的 AD 直接推出 $\Theta$ 以下弱分割基数共尾。[技术篇 O](LAR_AD_PLUS_ORDINAL.md) 从弱分割性质直接证明需要的序数着法博弈决定性。

第 3、4 项只在末尾使用。得到第 5 节的见证选取以前，不调用它们。

## 2. 把地面 $\Sigma_1$ 真值送入对称坍缩

在 $V_\kappa$ 中固定一对表示 $A$ 的 $<\lambda$ 互补树 $T,S$，可取自[定理 T](LAR_AD_PLUS_TREES.md)。记 $Q$ 为 $\eta$ 对应的有限支撑坍缩乘积。对任一携带这些资料的传递 ZFC 地模型 $M$ 和相应泛型 $G$，使用该模型自己的参数，记
$$
 B_G=\bigcup_{m<\omega} B^{M[G\upharpoonright m]},\qquad
 A_G=p[T]^{M[G]}\cap B_G,\qquad
 C_G=L^{M[G]}(A_G,B_G).
$$
当 $M$ 是坍塌的小模型，式中 $T$ 指其原像。这里没有引入全部派生点类。$C_G$ 的实数恰为 $B_G$，按[主证明的尾部齐性论证](LAR_AD_PLUS.md#21-为什么实数恰为-b)即可证明，只需固定树参数、有限多个实数名和有界阶段。

令 $\psi(A,B,a)$ 为集合论 $\Sigma_1$ 公式，$a$ 为实数或一份固定长度的实数元组。即 $\psi$ 形如 $\exists u\,\vartheta$，$\vartheta$ 只有有界集合量词。以下所有出现的公式都固定，不要求用一个真值谓词覆盖所有真类公式。

**引理 B1。** 若 $C\models\psi(A,B,a)$，则
$$
 V_\kappa\models\mathbf 1_Q\Vdash
 C_{\dot G}\models\psi(A_{\dot G},B_{\dot G},\check a).
 \tag{B1}
$$

**证明。** 在引理 M 的初始参数中加入 $T,S,a$，在测试壳要求中加入 $C\models\psi(A,B,a)$ 及所需有限片段。实数原像由逐点固定性仍是 $a$。令 $T_\infty,S_\infty$ 为两树在低层极限的对应像。具体地，先取初始小源原像，再经零轮到极限的映射送入 $N_\infty$。返回映射 $e$ 将它们送回这次**指定的** $T,S$。尾映射 $j$ 把两树逐点保留到 $N$。

测试壳中的 $L^P(A_0,B_0)$ 满足 $\psi(A_0,B_0,a)$。由引理 M、[主证明第 4 节的分支返回](LAR_AD_PLUS.md#4-谓词延拓与原测试壳的逐点一致)及相对层的逐层比较，
$$
 L^P(A_0,B_0)\subseteq L^{N[H]}(A_H,B_H),\qquad
 (A_H,B_H)=(A_0,B_0).
$$
所以原存在见证仍有效。由真值引理，$N$ 中某个条件迫使相应的相对化语句。$\check a$、两棵树和 $B_{\dot G}$ 在乘积的坐标内置换下保持，$A_{\dot G}$ 及 $C_{\dot G}$ 由它们定义。任意两个条件可经这种置换移至相容，因此顶条件已迫使该语句。

这是 $N$ 中关于集合参数的一阶断言。由 $j$ 的初等性拉回 $N_\infty$，再由 $e$ 的初等性送入 $V_\kappa$，得到 (B1)。$\square$

## 3. 反向的单个分支读法

**引理 B2。** 设 $M$ 是可数传递模型，$s:M\to V_\kappa$ 初等，值域包含 $\eta,T,S,A$ 和地面实参数 $a$。设 $G$ 为相应的 $M$-泛型。若 $x\in B_G$ 且
$$
 C_G\models\psi(A_G,B_G,a,x),
$$
则 $C\models\psi(A,B,a,x)$。这里 $G$ 和 $x$ 是 $V$ 中的对象。此结论不能直接拿去读任意外部新分支。

**证明。** 分三步说明带树参数的 [Neeman 引理 8.5 及习题 8.20](https://math.ucla.edu/~ineeman/detLR.pdf/#page=71) 在这里需要的形式。

1. **冻结前缀。** 取 $m>0$ 使 $x$ 已在 $M[G\upharpoonright m]$，取该前缀上的实数名 $\tau$。由尾部齐性，在前缀扩张中，尾部的顶元已经迫使上述语句。于是有 $p\in G\upharpoonright m$，把它作为其余行为空的条件，就在 $M$ 中迫使相应语句。这里的真值是对全乘积的断言，只有支持这条断言的条件和 $\tau$ 取在前缀上。
2. **保留同一输入。** 从这份前缀启动[`ab_test_run_l`](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/TestRun.lean#L974)。取可数测试壳 $P$，使 $M$ 及其成员、初始泛型和指定实参数均被反坍塌固定。在测试要求中放入本次待检验的相对化语句及所需有限片段。若用反证，放入该语句的否定与其余真要求的合取即可。取[未加高的吸收极限](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/Realization.lean#L889) $M_\infty$ 和其泛型 $H$。有初等映射 $i:M\to M_\infty$、$r:M_\infty\to V_\kappa$，满足 $r i=s$。$H$ 接受 $G\upharpoonright m$ 中条件的像，且 $B_H=B\cap P$。对于每一位 $k$，在前缀泛型中取判定 $\tau(k)$ 的条件。它的像在 $H$ 中判定同一位为同一自然数，故 $i(\tau)^H=x$。这并未要求 $i(\tau)=\tau$。又因 $i(p)\in H$，$C_H$ 满足输入断言。
3. **沿较短模型向上读。** 返回方块可将 $r$ 分解为进入 $P$ 内原目标秩层的映射和测试壳反坍塌的限制。故 $M_\infty$ 的序数高度由 $P$ 中的序数所界。泛型扩张不增加序数。按主证明第 4 节，逐个返回 $i(T_M),i(S_M)$ 的分支节点，其中 $T_M,S_M$ 为 $s$ 下的原像。得到 $A_H=A\cap B_H$。同一传递种子和共同层比较给出
   $$
   C_H\subseteq L^P(A\cap B_H,B_H).
   $$
   由有界矩阵的绝对性，$P$ 内的相对模型满足 $\psi$，再由有限反射得到 $C\models\psi(A,B,a,x)$。

这对应[原单行上传](../YesMetaZFC/SetTheory/LargeCardinal/Absorption/LarUpload.lean#L59)和[前缀真值迁移](../YesMetaZFC/Model/Forcing/Collapse/ProductTruthPrefix.lean#L167)的数学内容。仓库现有 `ab_lar_lemma85_l` 使用全局拓扑条件和名字。这里在纸面上改用固定的地面树来解释谓词，保留了原吸收步骤。$\square$

引理 B1、B2 中的两个高度不等式方向不同。前者要把地面见证送到扩张，使用可测尾迭代越过测试壳。后者要把扩张见证送回地面，使用仍在测试壳高度以内的极限。二者组合还给出 (B1) 的逆向，只要取含这些参数的可数初等子结构及泛型，应用 B2 即可。

## 4. 单个实数查询与所有小力迫

**引理 B3。** 假定 $Y\subseteq B$，在 $C$ 中有两条带参数 $A,B,a$ 的 $\Sigma_1$ 公式 $\psi_+(x),\psi_-(x)$，正好分别刻画 $Y$ 及其补集。则 $Y\in\Gamma$。

**证明的第一步，统一覆盖。** 两个公式的见证可加标签。由 $C$ 中的收集公理，
$$
 \forall x\in B\;(\psi_+(x)\lor\psi_-(x))
$$
有一个 $\Sigma_1$ 的表达式，即存在一个集合，使每个 $x\in B$ 至少有一侧的见证在其中。由 B1，$V_\kappa$ 中的全乘积顶条件迫使这一覆盖对全部 $B_{\dot G}$ 成立。只需覆盖，不必先把互斥性也写成 $\Sigma_1$。

**第二步，构造查询树。** 对每一侧在 $V$ 中造树 $K_\pm$，辅助字母可以用 $V_\kappa$ 的元素和自然数编码。对局坐标为 $x\in B$。一条枝记录以下数据。

* 一列 $v_i\in V_\kappa$，值域包含全部指定常数 $\eta,Q,T,S,A,a$，并对预先选好的 $(V_\kappa,\in)$ 的 Skolem 函数封闭。枚举允许重复。
* 值域中的条件 $p$ 和名字 $\tau$。按 $V_\kappa$ 中的力迫关系，$p$ 迫使 $\tau\in B_{\dot G}$ 且 $C_{\dot G}$ 中的相应一侧公式对 $\tau$ 成立。
* 一列值域中的下降条件 $p_k\le p$。当 $v_k$ 是 $Q$ 的稠密开子集时，要求 $p_k\in v_k$。同时 $p_k$ 判定 $\tau(k)=x(k)$。

具体树可以只做有限检查。先把指定常数放在固定位置，把名字和条件也用位置给出。每个 Skolem 函数在每个有限指标元组上的输出附一个位置，每个 $p_k$ 也附一个位置。固定一套自然数调度，已读到相关位置时核查等式、隶属与力迫表，尚未读到的延后核查。若按部就班地只核查前 $m$ 项，须在以后各层重查此前待定项。每个违例都在某个有限长度暴露。Skolem 表和对固定公式的力迫表是 $V$ 中的集合。所有参数和检查表均在建树时固定，无需在分支中断言某个任意编码的模型外部良基。

**第三步，地面正确性。** 在 $V$ 的分支上坍塌枚举的值域，得 $s:M\to V_\kappa$。下降条件的原像生成 $M$-泛型，因为每个稠密集的向下闭包也在相应模型中，并会被枚举。名字的原像在该泛型下取值为 $x$。由 B2，得到 $C\models\psi_\pm(x)$。因此两个地面投影不交。纤维积树的良基秩将不交性保持到任意力迫扩张。

**第四步，覆盖新实数。** 令 $H$ 是整个 $Q$ 的 $V$-泛型。在 $V[H]$ 中取任一有界阶段的实数 $x$。它有一个 $V_\kappa$ 中的前缀名字，因为该阶段偏序大小 $<\lambda$，逐位的好名字具有 $<\kappa$ 的秩。于是 $x\in B_H^{V_\kappa[H]}$。由第一步与真值引理，某个 $p\in H$ 和名字 $\tau$ 满足第二步的某一侧要求。

在 $V[H]$ 中取带有 $H$ 谓词、旧 Skolem 表及指定参数的旧结构 $V_\kappa^V$ 的可数初等子结构，使其包含 $p,\tau$。在这一子结构中逐步选择 $H$ 内的下降条件，满足所有稠密开要求并判定各位。每一步的存在性来自 $H$ 的泛型性，再由带谓词结构的初等性将选择限制回子结构。其枚举及这些选择给出所需分支。这里没有预先假定某个旧可数壳与新泛型的交已经是壳上的泛型。

对任意 $|\mathbb P|<\lambda$ 和 $V$-泛型 $g$，选 $i$ 使 $|\mathbb P|\le\delta_i$。乘积
$$
 \mathbb P\times\operatorname{Col}(\omega,\delta_i)
$$
大小为 $\delta_i$，末因子使其可数且在每个条件下可分出 $\delta_i$ 个互不相容的直接细化。由[主证明第 2.2 节的稠密树构造](LAR_AD_PLUS.md#22-仓库的乘积给出同一个对称实数域)，它与第 $i$ 坐标的坍缩力迫等价。必要时先给 $\mathbb P$ 添顶元。因此可在 $V[g]$ 的进一步扩张中取得整个 $Q$ 的泛型 $H$，满足
$$
 V[g]\subseteq V[H\upharpoonright(i+1)]\subseteq V[H].
$$
给定 $x\in B^{V[g]}$，某侧的 $K_{\pm,x}$ 在 $V[H]$ 中有枝。若在 $V[g]$ 中无枝，则该截面树在 $V[g]$ 中有序数秩，矛盾。故分支存在性降回 $V[g]$。取平凡力迫还给出地面覆盖。至此同一对 $K_+,K_-$ 证明了 $Y\in\Gamma$。$\square$

这里可以对照 [Neeman，定义 8.12 和断言 8.15 至 8.18](https://math.ucla.edu/~ineeman/detLR.pdf/#page=74) 以及[仓库的正负树分支读取](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/QueryTreeTruth.lean)。所用的全乘积始终是同一个。遍历小偏序时只改变用于吸收的坐标 $i$，无需比较不同截断所得的最小反例。

## 5. 从任意存在见证中挑出一个局部泛 Baire 实数集

**定理 B4。** 对固定的 $\Sigma_1$ 公式 $\Phi(X,A,B,a)$，若
$$
 C\models\exists X\subseteq B\ \Phi(X,A,B,a),
$$
则存在 $X\in C\cap\Gamma$ 满足同一公式。这里 $a$ 可以是任意有限个实参数。结论只保证至少有一个这样的 $X$，并未说原来所有见证都属于 $\Gamma$。

**证明。** 把 $\Phi$ 记作 $\exists u\,\theta(X,u,A,B,a)$，其中 $\theta$ 有界。令 $S_0=\operatorname{TC}(\{A,B\})$。先在 $C$ 中取一组见证 $X_0,u_0$。按相对层的有限参数呈示，可以固定额外的一个实数 $b$ 和一个公式 $\chi$，使某对序数 $\alpha,q$ 满足
$$
 X_0=\{x\in B:J_\alpha(S_0)\models\chi[S_0,b,q,x]\}.
 \tag{B2}
$$
所需参数在该层中。这里可直接使用[`jp_presentation_l`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffModelMinimum.lean#L289) 与[有限实参数表示](../YesMetaZFC/SetTheory/InnerModel/Relative/LarParameters.lean)。取仓库已有的固定公式 `lr_payoff_m` 即可，参数顺序正是 $S_0,b,q,x$。在 $C$ 内重算各层给出同样的对象。也可以从初始的有限种子参数和序数参数定义出发，把有限个实数交织为 $b$，用序数码收进其余参数，再把固定定义反射到足够高的相对层。$b$ 此后不再变化。

对序数三元组 $(\alpha,q,\beta)$，称其合格，若 (B2) 以该组前两个坐标定义出实数集 $X$，且在 $J_\beta(S_0)$ 中有 $X,u$ 满足 $\theta$。第三坐标专门界住见证，避免假定见证已在定义 $X$ 的那一层中。按最大坐标在先、再按三元组字典序在后的良序选最小合格组。给定一组合格见证，只需在该组及其集合大小的前驱中取最小元。固定一组时，(B2) 唯一确定 $X$，虽未必唯一确定 $u$。

验证选中集合的正负成员性都是以 $A,B,a,b$ 为参数的 $\Sigma_1$ 性质。对声称选中的三元组，令 $\nu$ 为其最大坐标的后继。一次存在量化下列集合资料。

* 种子 $S_0$ 及其传递闭包证书。可取从 $\{A,B\}$ 出发逐次作并、再沿 $\omega$ 合并的递归图，或直接使用[两参数种子的有界刻画](../YesMetaZFC/SetTheory/InnerModel/Relative/LarSeed.lean)。
* 所有 $\xi<\nu$ 的层和运算证书。相对层的递归可用[`ja_initial_certificate_l`](../YesMetaZFC/SetTheory/InnerModel/Relative/PayoffModelMinimum.lean#L377) 的整段图检查。每个局部步骤只访问证书中已有的集合。
* 所选三元组、$X$ 和 $u$。

合格性只需在相应的层内找 $X,u$，用 $X\subseteq B$ 和对 $x\in B$ 的双向核验读 (B2)。固定的 $\chi$ 被相对化到给定集合，因而有界。检验此前各组不合格时，三个坐标均在 $\nu$ 内，待检验的 $X',u'$ 在标出的 $J_{\beta'}(S_0)$ 内。所有否定都只作用于有界检查。最后附上 $x\in X$ 或 $x\notin X$。递归唯一性使不同证书给出同一组和同一个集合。因此两侧的 $\Sigma_1$ 公式准确划分实数。B3 给出 $X\in\Gamma$。$\square$

**推论 B5。** 对每个 $A\in\Gamma$ 都有 $L(A,B)\models\mathrm{AD}+\mathrm{DC}_{\mathbb R}$。

若 AD 失败，“$X$ 是一个不决定的收益”可以用 $\Sigma_1$ 证书表达。整数步策略按自然数上的有限局面编号编码为实数。某个策略失败只需存在一个与它相容、判错胜负的对局。对两方所有策略的量词都可以限制在 $B$ 内。局面、编号和运算的固定资料可放入存在见证。也可直接反射到一个含全体实数的传递集合，使用[`det_image_l`](../YesMetaZFC/Model/SetTheory/Images/GameCanonicalImage.lean#L16) 所表达的绝对性。由 B4 取一个这样的 $X\in\Gamma$，与第 1 节的双树决定性矛盾。背景给出的获胜策略码属于 $B$，所以确实传回 $C$。$\mathrm{DC}_{\mathbb R}$ 由背景 ZFC 中得到的链编码为一个实数而成立。

事实上，[`lar_dc_d`](../YesMetaZFC/SetTheory/InnerModel/Relative/LarDC.lean) 在背景 ZFC 中对所有实数集参数都给出完整 DC。因此在下文的 $D_X=L(F,B)$ 内，也可在建立 AD⁺ 之前直接使用完整 DC。

## 6. 只为单个 $X$ 构造上方模型

**引理 B6。** 给定 $X\in C\cap\Gamma$，存在同实数的 $D_X\supseteq C$，满足 $\mathrm{ZF}+\mathrm{AD}+\mathrm{DC}_{\mathbb R}$，其中 $X$ 和 $B\setminus X$ 均有 Suslin 表示，所用字母表可界在 $\Theta^{D_X}$ 之下。

**证明。** 由第 1 节第 3 项，分别取 $X$ 和 $B\setminus X$ 上的半尺度。把它们的预良序比较关系按自然数标记。将这些关系与 $A,X$ 一起编码成一个实数集 $F$，则 $F\in\Gamma$。只把**比较关系**编码进去，未要求序数值函数以实数编码。令 $D_X=L(F,B)$。由 B5，它满足所需的 AD 和依赖选择。它包含 $A,B$ 和全部序数，因此包含 $C$。

在 $D_X$ 中重建各预良序 $\preceq_i$ 的秩 $\varphi_i$。全体实数及其实数列相同，比较关系相同，良序商的序型也相同。故半尺度条件仍成立，即当 $x_m$ 收敛到 $x$、且对每个 $i$，$x_m$ 最终落在同一个 $\preceq_i$ 等价类中时，$x$ 属于相应集合。这个条件只需实数序列和比较关系。

以 $X$ 为例。作树，其长度为 $m$ 的节点 $(s,t)$ 要求有 $y\in X$ 满足
$$
 y\upharpoonright m=s,\qquad \forall i<m\ \varphi_i(y)=t(i).
$$
$X$ 中每点给出一条枝。反过来，在枝的每一级取一个见证实数 $y_m$。$\mathrm{DC}_{\mathbb R}$ 足以得到这一列。它收敛到第一坐标且各个秩最终常值，半尺度条件保证第一坐标属于 $X$。补集同理。把两列秩函数合在一起，所有用到的序数构成某个实数满射像或其初段，用自然数标签和实数参数即可统一枚举。故可取一个非零共同序数界 $\beta<\Theta^{D_X}$。$\square$

## 7. 从传递反例见证收口

**引理 B7。** 在 B6 的 $D_X$ 中，$X$ 有 $\infty$-Borel 码，并且对每个 $0<\gamma<\Theta^{D_X}$ 和连续 $f:\gamma^\omega\to B$，$f^{-1}[X]$ 的博弈有胜策。

先说明第一项。令 $T$ 为 $X$ 在 $\omega\times\beta$ 上的表示树，$\chi$ 为良序集 $\beta^{<\omega}$ 的 Hartogs 数。对 $s\in\beta^{<\omega}$ 和 $\alpha\le\chi$ 同时递归作码
$$
 F_{\alpha,s}(x)\ \longleftrightarrow\
 [s\in T_x]\ \land\ \bigwedge_{\xi<\alpha}\bigvee_{b<\beta}
       F_{\xi,s^\frown b}(x).
$$
节点判断是开闭的，其余运算均按指定良序进行。若 $T_x$ 有枝，沿枝的每个节点满足全部相应公式。若 $T_x$ 无枝，由于节点集可良序化，它良基。在良基树上，$F_{\alpha,s}$ 表示节点存在且秩至少为 $\alpha$。树中出现的秩没有间隙，给每个出现的秩取固定良序下的第一个节点，知根的秩严格小于 $\chi$。因此 $F_{\chi,\varnothing}$ 表示 $X$。这里没有用 $\chi$ 正则。

第二项按[技术篇 O 第 5 节](LAR_AD_PLUS_ORDINAL.md#5-回到引理-b7)处理。在 $D_X$ 内沿 $f$ 取两棵树的连续原像，由技术篇 K 取 $\Theta$ 下高于两种字母表的弱分割基数。让辅助博弈的一方为对方的截面树逐层标号。两份辅助博弈中总有一份能迫使标号失败，否则可构造两棵树同时无枝的对局。再用二色分割消去胜策对标号的依赖，就得到 $D_X$ 内的原博弈胜策。也可直接引用 [Larson 定理 3.19](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=10) 或 [Jackson 定理 2.20](https://sites.math.unt.edu/~sjackson/papers/strad_27.pdf#page=31)。

**定理 B8。** $C\models\mathrm{AD}^+ + \mathrm{DC}$。

**证明。** 由 B5 后的说明可得完整 DC，特别有 $\mathrm{DC}_{\mathbb R}$。还需为每个实数集取得无穷 Borel 码和序数博弈胜策。令 $\mathcal F$ 为下传定理 D 中选定的有限片段。对 $X\subseteq B$ 考虑一个存在断言
$$
 \exists Z\ \left[
 \begin{array}{l}
 Z\text{ 传递},\quad A,B,X\in Z,\quad
 Z\models\mathcal F+\text{“}B=\omega^\omega\text{”},\\
 Z\models\text{“}X\text{ 没有 }\infty\text{-Borel 码，或存在 }
     \gamma,f\text{ 使 }f^{-1}[X]\text{ 的指定博弈不决定”}
 \end{array}\right].
 \tag{B3}
$$
第二个析取项中的 $0<\gamma<\Theta$ 和 $f:\gamma^\omega\to B$ 的连续性也在 $Z$ 中要求。所有引号内的语句都是固定的。把它们的量词限制到 $Z$ 就是有界检查，所以 (B3) 是 $\Sigma_1$ 公式。

若 $C$ 中 $\mathrm{AD}^+$ 失败，在 $C$ 内取一个出问题的 $X$，再用有限 Lévy 反射取得 (B3) 所需的 $Z$。由 B4，在 $C$ 内可以改取一个满足 (B3) 的 $X\in\Gamma$，同时有它自己的见证 $Z$。该 $Z$ 不必与最初选择的相同。

这时 $Z\in C\subseteq D_X$，$Z$ 传递，且 $B^Z=B^{D_X}$。若第一项失败见证成立，则 B7 给出的 $\infty$-Borel 码由[下传定理 D 第 5 节](LAR_AD_PLUS_TRANSFER.md#5-infty-borel-码需要多大)在 $Z$ 中产生相同集合的码。若第二项成立，则 $Z$ 中的满射 $B\twoheadrightarrow\gamma$ 在 $D_X$ 中仍是满射。由 D1，两边的 $\gamma$-对局相同，所以 $f$ 在 $D_X$ 中仍连续。由 B7 得到的胜策图依 D1 也属于 $Z$。两种情形都矛盾。$\square$

### 这个证明省去了什么

它不需要先建立整个 $L(\mathcal H^*,B^*)$ 的 $\mathrm{AD}^+$，也不需要证明任意 $X\in L(A,B)$ 都在 $\Gamma$ 中。对每个反例，只需 B4 提供一个可取半尺度的 $X$。把否定放在传递集合 $Z$ 内，使“没有高秩见证”的否定也可在外层作 $\Sigma_1$ 查询。正是定理 D 的**有限片段版本**保证这一做法有效。

沿展开路线，半尺度由两次可数平稳塔给出，弱分割及序数博弈由 K、O 给出。仍须使用吸收、双树决定性和单塔定理。Lean 中的 [`bg_dual_l`](../YesMetaZFC/SetTheory/InnerModel/Relative/BasisQuery.lean) 对固定的 `θ : Formula 1 3` 和 `θ.FreeClosed` 选取 $X'$ 及其传递见证，给出逐实数的正负查询。通用的[查询公式](../YesMetaZFC/Model/Forcing/Collapse/QueryProgram.lean) 让两侧共用吸收和秩投影证明。[`nm_basis_l`](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/DualTrees.lean) 保留两者在相对并类中的成员资格，并给出 `Tc_low_d` 所要求的支撑界和互补树。
