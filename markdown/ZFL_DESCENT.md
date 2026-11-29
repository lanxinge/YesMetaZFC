# ZFL 证明下降

本文维护 $\mathsf{ZFL}=\mathsf{ZF}+(V=L)$ 的纸面切消与证明提取。研究对象是给定推导的变换。集合论中可定义的见证、由输入构造的有限表达式、表达式的有效求值，分别记录。仓库已有 [ZFL 公理定义](../YesMetaZFC/SetTheory/Axioms/Constructible.lean) 和 [可构造内模型定理](../YesMetaZFC/SetTheory/InnerModel/Jensen/ZF/Model.lean)。下述坍缩推演的状态为纸面结果。

文献编号固定采用 Toshiyasu Arai 的 arXiv v5。引理 3.2 给出 $T(I)$ 对 ZFL 的保守性，推论 5.21 将有限层 $T(I,n)$ 的证明嵌入受控推导。原文定理 1.1 的结论是特定存在句的见证层级界。对任意 ZFL 证明给出有限编码的下降算法及其全局良基论证，仍是本研究的长期目标。[原文与版本](https://arxiv.org/abs/1101.5660v5) · [期刊版书目](https://doi.org/10.1017/jsl.2014.6)

## 证明图中的位置

| 层 | 分支 |
| --- | --- |
| 推导的末规则 | 大合取、大析取、两种反射公理、两种坍缩规则、切，共七种。引理 5.27 将切再分为低秩、高秩非临界、临界反射、临界有界存在，合计十个主分支入口。 |
| 参数的生成 | 种子、序数加法、$\omega$ 的幂、两种 $\Psi$ 值、Skolem 值、两种 Mostowski 坍缩值，共八种。 |
| 本文处理的节点 | 引理 5.27 情形 3.3 中的一般存在式。特殊的反射点存在式由引理 5.23(3) 单独处理。 |

~~~mermaid
flowchart LR
    P["正前提"] --> B["第一次坍缩给出 β₀"]
    B --> Q["构造共同切公式 Q"]
    N["负前提"] --> R["在原高度取得 ¬Q"]
    Q --> R
    R --> S["第二次坍缩给出 β₁"]
    Q --> K["证明 rk Q 小于 β₁"]
    S --> K
    B --> J["在 π 处重切"]
    K --> J
    J --> T["回到目标 λ"]
~~~

## 可复用的参数结论

本节取 $\Omega=\omega_1$，$B_\gamma=\mathcal H_{\gamma,n}(\varnothing)$，$\delta_\gamma=\Psi_{\Omega,n}(\gamma)$。所有阶段都在固定 $n\ge2$ 的允许区间内。

| 适用范围 | 纸面结论及所用理由 |
| --- | --- |
| 有限支撑在主坍缩点的准入 | $B_\gamma\cap\Omega=\delta_\gamma$。闭包内任一非零可数序数都有闭包内的满射 $\omega\twoheadrightarrow\alpha$，故该截段向下封闭，自身满足坍缩界的最小性条件。对 $\rho>\Omega$，由 $\Omega\in B_\gamma$ 得 $\Omega<\Psi_{\rho,n}(\gamma)$。因此在目标 $\Omega$ 检查一次支撑便足够。 |
| 同一基数上的连续坍缩 | 对两个坍缩值 $x,y$，设 $X_x=\operatorname{Hull}^I_{\Sigma_1}(x\cup\{\Omega\})$。若先作 $F_x$ 再作 $F_y$，当 $x<y$ 时，$F_x(I)<y$，全像已在 $L_y$ 内，由 $F_y$ 固定。当 $y\le x$ 时，复合的定义域恰为 $L_y$，其上逐点固定。理由是 $X_y\cap L_\Omega=L_y$，而 $F_x$ 的像可数。该计算针对集合参数，变换公式时还要读出新引入的量词界。 |
| 对象序数的有限后继 | 对序数 $p<I$，从 $p$ 能构成 $p+1$，从 $p+1$ 能以并集取回 $p$。具名参数 $p+k$ 与 $p$ 可共用支撑，$F(p+k)=F(p)+k$。若把 $p+1$ 整个序数用作生成集，则另外加入的是边界点 $p$。 |
| 归约标签上的有限后继 | 若 $\xi<\Psi_{\rho,n}(t)$，则 $\xi+k<\Psi_{\rho,n}(t)$ 对每个有限 $k$ 成立，因为界下的序数是种子，且受控闭包对后继封闭。这正是本节点从 $\beta_1$ 留出重切高度 $\beta_1+1$ 所需的性质。 |

以上结论使用定义 4.4 的生成规则、命题 4.6 的带支撑比较以及定义 5.7 对无界量词的相对化。[坍缩与严格比较](https://arxiv.org/pdf/1101.5660v5#page=16) · [公式的坍缩像](https://arxiv.org/pdf/1101.5660v5#page=20)

## 临界有界存在切

### 节点及局部不变量

固定 $n\ge2$。记 $H_t^\Theta=\mathcal H_{t,n}[\Theta]$，$H_t^\Theta(X)=\mathcal H_{t,n}(\Theta\cup X)$，并将 $(H_t^\Theta,\kappa,n)\vdash_c^h\Delta$ 简写为 $[t;\kappa]\vdash_c^h\Delta$。上标是高度上界，下标是**严格**切秩上界。$R^+$ 是论文的不可数正则序数连同顶端记号 $I$。取引理 5.27 的目标 $\lambda$、源参数 $\sigma$ 和对应切秩界 $\mu$。在 $\sigma\in R^+$ 时取 $\mu=\sigma+1$，在其余允许的极限阿列夫情形取 $\mu=\sigma$。假定原引理的高度条件 $\gamma+\omega^{\sigma+a}<\omega_{n+1}(I+1)$，其中 $\omega_j$ 是原文的有限次 $\omega$ 幂塔。

考虑同一切节点的两个前提

$$
 [\gamma;\sigma]\vdash_\mu^{a_0}\Gamma,C,\qquad
 [\gamma;\sigma]\vdash_\mu^{a_0}\Gamma,\neg C,\qquad a_0<a ,
$$

其中 $C=\exists z\in d\,A(z)$，$\lambda\le\pi=\operatorname{rk}(C)=\operatorname{rk}_L(d)<\mu$，$\pi\in R^+$。于是 $\lambda\le\pi\le\sigma$，源阈值确是 $\max(\sigma,\lambda)=\sigma$。$A$ 的内部常元量词界均有 $L$-秩 $<\pi$。$\Gamma$ 属于引理的末序列类 $\Sigma^{\Sigma_{n+1}}(\lambda)$，$\gamma,\lambda,\sigma$ 在源闭包中。对各 $\rho\in R^+$、$\rho\ge\lambda$，$\Theta\subseteq\mathcal H_{\gamma,n}(\Psi_{\rho,n}\gamma)$。前提的参数和高度由定义 5.12 的式 (22) 给出。归纳的主参数是 $\mu$，次参数是 $a$。[输入条件与式 (25)、(26)](https://arxiv.org/pdf/1101.5660v5#page=30)

### 原量词域为何必须保留

v5 定义 5.25 印出的替换是把外层域 $d$ 换为 $L_b$。对一般集合参数 $d$，负侧据此需要将遍历 $d$ 的全称前提，重放给 $L_b$ 中的每个元素。以下例子直接检验这项要求。[定义 5.25、引理 5.26](https://arxiv.org/pdf/1101.5660v5#page=29)

取 $\pi=d=\omega_1$、$b=\omega$，以及

$$
 A(z)=(1\in z)\land(0\notin z)\land\neg\operatorname{Reg}(0).
$$

附加的真文字 $\neg\operatorname{Reg}(0)$ 使此式按定义 5.9(7) 遍历全域。$\operatorname{rk}(C)=\omega_1$。每个 $z\in d$ 都是序数，$1\in z$ 蕴涵 $0\in z$，所以 $\forall z\in d\,\neg A(z)$ 成立。其各分支只需选取一个真文字，给出统一有限高度的无切推导。但 $\{1\}\in L_\omega$ 满足 $A$，新全称式在该分支为假。这个反例针对 v5 字面替换在**任意集合域**上的负向重放。对于 $d=L_\pi$，原量词域已包含 $L_b$。

以下仍按“正侧给界、负侧同界、在较低秩重切”的路线。对遍历全域的量词，取实际的新域

$$
 e=d\cap L_{\beta_0}\quad(d\in L_I),\qquad e=L_{\beta_0}\quad(d=L_I).
$$

用 $e$ 作量词常元可以保留分支的原矩阵 $A(z)$，也不必在每个分支上另加一层合取消去。这一点关系到负前提能否保住高度 $a_0$。

### 第一次坍缩与两侧共用的公式

设 $u=\omega^{\sigma+a_0}$，并记

$$
 t=\gamma+\omega^{\sigma+a},\qquad t_0=\gamma+u,\qquad
 \beta_0=\Psi_{\pi,n}(t_0).
$$

正前提的 $C$ 在目标 $\pi$ 的末序列类内。以 $(\mu,a_0)<_{\rm lex}(\mu,a)$ 调用次归纳，得到 $[t_0+1;\pi]\vdash_{\beta_0}^{\beta_0}\Gamma,C$。$t_0,\pi$ 由源支撑生成，故阶段 $t_0+1$ 可以生成 $\beta_0$。$e$ 由 $d,\beta_0$ 经构造层和交集生成。

**遍历全域的量词（定义 5.9(7)）。** 取 $Q=\exists z\in e\,A(z)$。此临界情形中 $\operatorname{rk}(A(0))<\pi\le I$，所以矩阵没有以 $L_I$ 为域的无界量词。若它只用纯集合语言，则 $d\in L_I$ 时 $C$ 是 $\Delta_0$，$d=L_I$ 时至多是 $\Sigma_1$，会按 5.9(6) 处理。因此这里的矩阵含扩张谓词，换域前后均按 5.9(7) 分支。对两侧分别标记末序列中要替换的公式，沿其推导高度归纳。

- 正侧主析取所选 $w\in d$ 满足 $\operatorname{rk}_L(w)<\pi$。此处阈值已降到 $\pi$。若该步高度为 $h$，式 (23) 给出 $\operatorname{rk}_L(w)<h\le\beta_0$，从而 $w\in e$。保留原指标 $w$、子推导的高度和原矩阵 $A(w)$。
- 负侧主合取只需对 $w\in e$ 给出 $\neg A(w)$ 的原分支。以同一个 $w\in d$ 调用原前提，在同一扩张 $H[\{w\}]$ 中递归。负侧无需 $a_0\le\beta_0$。
- 其他主公式的规则沿原前提递归。$F$ 规则只搬运纯公式，含扩张谓词的标记公式在该规则中随旁列传递。临界反射公理的专用主公式已排除。若同一公式还承担切前提等其他作用，保留该未标记作用再收缩。新增的域常元 $e$ 已在控制算子内，各步可以沿用原高度。

**规范单指标的量词（定义 5.9(6)）。** 此时矩阵纯且有界。令 $w=\mu z\in d\,A(z)$，使用原文规定的最小见证及空搜索时的默认值 $0$。两侧使用同一规范名字，取

$$
 Q=(w\in d)\land A(w).
$$

对 $d=L_I$，成员文字按定义 5.9 用真文字表示。引理 5.22 的正反两向反演直接产生 $Q$ 和 $\neg Q$，并保持各自高度。$w$ 属于由 $k(C)$ 生成的 $\Sigma_n$ 闭包，真见证在 $d$ 内，默认值为 $0$，两者的 $L$-秩均 $<\pi$。由原支撑，$w$ 属于 $\mathcal H_{t_0,n}(\beta_0)$，而该闭包在 $L_\pi$ 内的部分为 $L_{\beta_0}$，故 $w\in L_{\beta_0}$。所以限制到 $e$ 也保有同一最小见证，空搜索时继续取 $0$。保留成员文字使反演在两种情况下都有效。[定义 5.9](https://arxiv.org/pdf/1101.5660v5#page=22) · [引理 5.22](https://arxiv.org/pdf/1101.5660v5#page=27) · [引理 5.27 中的低层闭包性质](https://arxiv.org/pdf/1101.5660v5#page=31)

两种分解产生同一对前提

$$
 [t_0+1;\pi]\vdash_{\beta_0}^{\beta_0}\Gamma,Q,\qquad
 [t_0+1;\sigma]\vdash_\mu^{a_0}\Gamma,\neg Q .
$$

负侧先把控制算子从 $H_\gamma^\Theta$ 放宽到 $H_{t_0+1}^\Theta$。这里保留阈值 $\sigma$，以便下一次次归纳以 $\max(\pi,\sigma)$ 为源阈值。算子放宽可逐条重放定义 5.12；其中 $F$ 规则要求的支撑闭包也随之扩大。

### 第二次坍缩与严格切秩

先证 $\operatorname{rk}(Q)<\pi$。在全域情形，若 $\pi<I$，$\operatorname{tc}(\{e\})$ 的势 $<\pi$，因为 $e\subseteq L_{\beta_0}$ 且 $\beta_0<\pi$。在 $V=L$ 中取包含该传递闭包所有元素的 $\Sigma_1$-Skolem 闭包并作凝聚，所得 $L_\xi$ 的高度 $\xi<\pi$，坍缩固定 $e$，故 $e\in L_\pi$。若 $\pi=I$，则 $e=L_{\beta_0}\in L_I$。规范单指标情形中，原域 $d$ 只出现在成员文字里，代入矩阵的 $w$ 有 $L$-秩 $<\pi$。两种情况下定义 5.10 的有限次秩运算都留在 $\pi$ 以下。因而 $\neg Q$ 也进入目标 $\pi$ 的末序列类。仅由 $e\subseteq L_{\beta_0}$ 不能断言 $\operatorname{rk}_L(e)\le\beta_0$。[定义 5.10、命题 5.11](https://arxiv.org/pdf/1101.5660v5#page=23)

现在对负前提第二次调用次归纳，高度参数仍是 $a_0<a$，起始阶段已变成 $t_0+1$。输出为 $[t_1+1;\pi]\vdash_{\beta_1}^{\beta_1}\Gamma,\neg Q$，其中

$$
 t_1=t_0+1+u=\gamma+u\cdot2,\qquad \beta_1=\Psi_{\pi,n}(t_1).
$$

由 $u\cdot2<u\cdot\omega\le\omega^{\sigma+a}$ 得 $t_0<t_1<t$。令 $K_v^\rho=\mathcal H_{v,n}(\Psi_{\rho,n}(v))$。式 (26) 和生成规则将源支撑、$t_0,t_1$ 分别送入比较所需的 $K_{t_1}^\pi,K_t^\pi$。命题 4.6 的严格比较给出 $\beta_0<\beta_1<\Psi_{\pi,n}(t)$。特别地，$\beta_0$ 是 $K_{t_1}^\pi$ 的种子，$e$ 或 $w$ 均由其中的参数生成。命题 5.11(5) 再给出

$$
 \operatorname{rk}(Q)\in K_{t_1}^\pi\cap\pi=\beta_1 .
$$

这个严格不等式允许在同一控制算子、切秩界和前提高度下重切

$$
 \frac{[t_1+1;\pi]\vdash_{\beta_1}^{\beta_1}\Gamma,Q
 \qquad [t_1+1;\pi]\vdash_{\beta_1}^{\beta_1}\Gamma,\neg Q}
 {[t_1+1;\pi]\vdash_{\beta_1}^{\beta_1+1}\Gamma}.
$$

上面的 $\omega_1$ 算例同时检验了严格性。$d=\omega_1$ 时 $e=\omega_1\cap L_{\beta_0}=\beta_0$，所给矩阵是有限秩。定义 5.10 给出 $\operatorname{rk}(Q)=\omega\cdot\beta_0=\beta_0$。最后一个等式来自 $\beta_0$ 对较小序数的乘法封闭且是极限。因此只取第一阶段的切秩界 $\beta_0$ 会恰好卡在等号上。[命题 4.6–4.7](https://arxiv.org/pdf/1101.5660v5#page=16) · [引理 5.27 情形 3.3 的两次坍缩](https://arxiv.org/pdf/1101.5660v5#page=32)

### 从中间坍缩点回到目标

若 $\pi=\lambda$，$\beta_1+1<\Psi_{\lambda,n}(t)$，因为该坍缩界对其下的有限后继封闭。将控制阶段放宽到 $t+1$ 即可结束本节点。

若 $\lambda<\pi$，还须在目标 $\lambda$ 应用主归纳。下面给出选取较小主参数的一种具体做法。令 $\chi=\min\{\rho\in R:\beta_1<\rho\}$，由命题 4.5(6) 生成。在 $\pi=I$ 时 $\chi<I$，在 $\pi\in R$ 时 $\chi\le\pi$。

| 情形 | 新坍缩参数 $s$ 与切秩界 $\mu'$ | 输入高度 $h$ 与控制阶段 $\eta$ |
| --- | --- | --- |
| $\chi<\pi$ | $s=\chi,\ \mu'=s+1$。将重切所得的界 $\beta_1$ 放宽到 $\mu'$ | $h=\beta_1+1,\ \eta=t_1+1$ |
| $\chi=\pi$ | 写 $\pi=\aleph_{\alpha+1}$，取 $s=\aleph_\alpha$。在 $s\in R$ 时取 $\mu'=s+1$，在 $s$ 为奇异极限基数时取 $\mu'=s$ | $h=\varphi_{\beta_1}(\beta_1+1),\ \eta=t_1+1+h$，其中 $\varphi$ 为 Veblen 函数 |

第二行中，$\lambda<\pi$ 保证 $s\ge\omega_1$。命题 4.7 给出 $s<\beta_1<\pi$。区间 $[\mu',\beta_1)$ 不含 $R^+$，而 $\mu'+\omega^{\beta_1}=\beta_1$（坍缩界对其下的 $\omega$ 幂封闭）。引理 5.24(4) 因而把切秩降到 $\mu'$，高度和控制阶段如表。两行均有 $\mu'<\pi<\mu$。由命题 5.13 将阈值从 $\pi$ 降到 $\max(\lambda,s)$ 后，满足主归纳的输入形状。新控制参数由原支撑、$\beta_1$ 及表中的运算生成，$\Theta$ 的支撑条件随控制阶段增大而保留。[引理 5.24](https://arxiv.org/pdf/1101.5660v5#page=29) · [原文的回降步骤](https://arxiv.org/pdf/1101.5660v5#page=33)

回调产生 $t_2=\eta+\omega^{s+h}$。由于 $s,h<\pi\le\sigma$，$\sigma$ 对这里的 Veblen 函数和序数运算封闭，故 $t_2<\gamma+u\cdot3<t$。$\pi,t_1$ 在 $K_t^\lambda$ 内且 $t_1<t$，所以 $\beta_1=\Psi_{\pi,n}(t_1)$ 也在其中。表中的运算遂给出 $t_2\in K_t^\lambda$。再用命题 4.6 得 $\Psi_{\lambda,n}(t_2)<\Psi_{\lambda,n}(t)$，可放宽为所需的 $[t+1;\lambda]\vdash_{\Psi_{\lambda,n}(t)}^{\Psi_{\lambda,n}(t)}\Gamma$。

## 提取边界与接续问题

### 有限 Hilbert 证明的现有入口

`Project.Derives ZFL s` 展开为 `FirstOrder.Derives (fo_theory ZFL) [] (fo_sentence s)`。给定一棵 `HilbertDerivation (fo_theory ZFL) [] (fo_sentence s)`，就能按六种 Hilbert 构造子递归。只给出可证性命题时，底层的 `Provable` 将这棵树包装在 `Nonempty` 中。计算变换应接收显式树或已解码的证书。[Project 推导](../YesMetaZFC/SetTheory/Definitional/Project/Derivation.lean) · [Hilbert 推导核](../YesMetaZFC/Logic/FirstOrder/Derivation/Core.lean)

| 已有表示 | 可以直接使用的内容 |
| --- | --- |
| 自然数闭证明证书 | `intrinsic_zfc_nat_encode` 编码，`intrinsic_zfc_nat_decode` 恢复类型化证书，`intrinsic_zfc_nat_check` 检查给定闭句。已有往返等式、可靠性和完备性。这组具体入口对应支撑理论 `intrinsic_zfc_theory`。[编码与往返](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/NatEncode.lean) · [解码与检查](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/NatDecode.lean) |
| 带节点头的 Hilbert 树码 | `ProofTreeCode.readHeader` 在给定自由上下文下还原结论，`childCodes` 按规则标签取子证明。以 MP 节点为例，标签 `2` 的字段 `2`、`3` 分别是前提和蕴涵的证明码。`ReducedProofTree.derives_iff` 已为该表示给出支撑理论的具体实例。[树码](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ProofTreeCode.lean) · [子证明访问](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ProofTreeReplay.lean) · [具体实例](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/ReducedProofTree.lean) |

ZFL 的理论公理叶有 ZF 公理和 `vl_axiom` 两个分支。若输入约定为可检查的自然数，需在纯签名及其结构嵌入上对齐这两类叶证书。本次核对的具体自然数检查器验的是 `intrinsic_zfc_theory`。已有纯公式编码及其嵌入解码定理，也已有携带实际分离、收集模式正文的 ZFC 公理证书。直接以显式 ZFL 推导树开展纸面嵌入时，可以先使用树本身。[ZFL 公理叶](../YesMetaZFC/SetTheory/Axioms/Constructible.lean) · [纯公式编码的解码定理](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureQuotationFaithful.lean) · [ZF 模式证书所在的 ZFC 公理表示](../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/IntrinsicAxiomCertificate.lean)

仓库另有模型内部的 Jensen 构造推导码。`pc_coded_iff_l` 刻画集合属于 $L$ 当且仅当它有构造码，可用于研究集合参数的表示。[构造码覆盖定理](../YesMetaZFC/SetTheory/InnerModel/ProofCode/Coverage.lean)

### 从有限输入到受控节点

本节点给出了两个严格较小高度调用、一次低秩重切，以及跨坍缩点时的一个严格较小主参数调用。对全域分支，若用 $h_d,h_L$ 分别表示 $w\in d,w\in L_{\beta_0}$ 的依据，两侧分支访问所需的变换为

$$
 \text{正侧}\quad(w,h_d)\longmapsto(w,(h_d,h_L)),\qquad
 \text{负侧}\quad(w,(h_d,h_L))\longmapsto(w,h_d).
$$

正侧的 $h_L$ 由该节点的式 (23) 得到。负侧只作投影，访问原有的同一个子推导。$d=L_I$ 时 $h_d$ 是平凡的域条件。规范分支在两侧共用同一个 $\mu$ 表达式。以上是对已有受控推导的纸面变换。

### 反演遇到搬移后继参数的坍缩节点

在引理 5.22 的高度递归中，若标记的存在式是末次 $F$ 的主公式，必须从源语法恢复见证，并将其完整次公式穿过 $F$。取一个确实搬移见证的节点。令 $\lambda=\omega_1$、$\iota=\Psi_{\lambda,n}(0)$、$H=\mathcal H_{1,n}[\{\lambda\}]$，用阈值 $I$。阶段 $1$ 可对种子 $0$ 施加 $\Psi_{\lambda,n}$，故 $\iota\in H(\varnothing)$。取 $F=F_{\iota\cup\{\lambda\}}^{\Sigma_1}$。由 $\operatorname{Hull}_{\Sigma_1}^I(\iota\cup\{\lambda\})\cap\lambda=\iota$，有 $F(\lambda)=\iota<\lambda$。[Arai 定义 4.4、命题 4.5](https://arxiv.org/pdf/1101.5660v5#page=15) · [引理 5.22 的主公式情形](https://arxiv.org/pdf/1101.5660v5#page=28)

对有限输入 $k$，取 $p=\lambda+k$、$e=p+1$、$q=\iota+k$。令 $B(z,p)$ 是纯有界公式 $(\forall t\in z\,t\in p)\land(\forall t\in p\,t\in z)$。源式与目标式为

$$
C_0=\exists z\in e\,B(z,p),\qquad C=F''C_0=\exists z\in q+1\,B(z,q).
$$

有限后继由 $\Sigma_1$ 闭包生成，所以 $p,e$ 都在规则要求的 $\operatorname{Hull}_{\Sigma_1}^I((H(\varnothing)\cap\iota)\cup\{\lambda\})$ 中。坍缩保持后继，故 $F(p)=q$、$F(e)=q+1$。外延性给出 $B(z,p)\leftrightarrow z=p$，而 $p\in e$。因此源规范指标就是 $p$，目标规范指标就是 $q$。从节点中读 $k$，对两个基点各作 $k$ 次后继便得到它们的名字。

令 $Q_0=(p\in e)\land B(p,p)$、$Q=(q\in q+1)\land B(q,q)$，则 $F''Q_0=Q$，包括成员文字。若末次 $F$ 的原前提高度为 $a_0<a$，对该前提以源指标 $p$ 作同一反演的递归调用，在 $a_0$ 得到带 $Q_0$ 的前提。把已搬运的公式组中的 $C_0$ 换成 $Q_0$，重放同一次 $F$，在原高度 $a$ 得到带 $Q$ 的结论。$Q_0$ 是纯有界公式，且只含已准入的常元 $p,e$。对偶 $Q_0^\perp$ 同理，切秩界始终沿用原值。

这个节点有具体的正前提。对 $B(p,p)$ 的两个有界全称，反例集均为空，指标为 $0$。在次公式 $0\notin p\lor0\in p$ 选择真右项，析取、全称及两式合取的高度依次可取 $2,3,4$。再合入真文字 $p\in e$，在高度 $5$ 得 $Q_0$。用 $p$ 引入 $C_0$，高度可取 $p+1$，因为 $\operatorname{rk}_L(p)=p$。最后在 $p+2$ 作 $F$ 得 $C$。对这棵树执行反演，可直接取出弱化前生成 $Q_0$ 的子推导，重放 $F$，高度 $6$ 即得 $Q$。这里处理的是临界切所调用的反演子程序中的一个分支。任意有界正文仍须从具体表示中取得源指标与像的对应。

### 公理叶及其支撑

有限输入的嵌入已有 ZFL 公理叶的语法反解，分离、收集、幂集的有限层模板，四种非叶规则的参数与高度传递，以及空集公理全称概括的逐节点算例。正则叶从指定的集合归纳实例到仓库闭句可取高度 $I\cdot2+5$。全域全称节点按合法 $w$ 返回子推导，临界切的负侧投影复用这一访问方式。[有限 ZFL 嵌入与正则叶](ZFL_EMBEDDING.md)

收集内层在给定支撑参数的 $v=\Psi_{I,n}(\tau)$ 时，可以多用一次有界切，将高度 $h=I\cdot2+k$ 的 $\Gamma,\exists y\,\theta$ 变为高度 $h+2$ 的 $\Gamma,\exists y\in L_v\,\theta$。固定 $n$ 时，所有实际 $\Psi_{I,n}$ 层的并仅为某个 $L_{\delta_n}$。第 5.27 引理已有支撑的节点可取 $\Psi_{I,n}(\beta)$，以阶段 $\beta+1$ 消去对应反射切。

对含无界量词且保留收集外框的正文，若源见证公式为 $\Sigma_k$ 且 $n\ge k+1$，可用 $\mathcal H_{0,k}$ 的对象部分容纳负量词传回的所有规范指标。这直接给出任意赋值下的无切负前提，免去原来的序数比较。固定 $n=k$ 的一般负侧、有界正文的规范收集集、其余公理叶、引理 5.22 在一般 $F$ 主公式处的有效见证运输，以及全局良基论证仍待完成。[受控收集与反射点](ZFL_COLLECTION.md) · [规范见证的计算界线](ZFL_EMBEDDING.md)
