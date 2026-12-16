# 无 Woodin 分支的截止期　只在孤立指标处读取超幂

**本篇解决的环节。** 从 Mitchell–Steel 前鼠的局部结构到 MAD 排程，尝试在提升情形跳过 [Schimmerling 预印本](https://arxiv.org/pdf/math/9702205) 的第三型补全 Lemma 1.4。关键是[排程定理 7.1](MAD_DEADLINE.md)。只要共尾地多的位置能重算早期截面即可。我们可以决定在哪些位置停下来读图，完全不必要求停止点是所取序列的积点。

本篇使用该预印本的记号，简称 S。保留 S 的分类、壳行、平凡行、实际因子图 1.1(1)–(3) 以及普通情形 1.1(6)–(7) 所需的精细结构和凝聚。特别地，不是把所有第三型前鼠从理论中删掉。用第三型作**原始提升行**和要在第三型**中间超幂**上重作凝聚是两件不同的事。这里仅省去后者。此路线没有证明完整的弱方阵或引理 9.3 的宽度一方阵。

## 1　工作环境

先在 $K_*=L[\vec E]$ 中工作。令 $\kappa>\omega_1$ 是一个极限基数，$\theta=\kappa^+$。对 $K_*$ 计算为正则的 $\kappa$，也可以直接用[小截面计数](MS_TRACE_LISTS.md)的 §1。下面对极限基数统一给出提升步。实际应用中 $\kappa$ 在 $V$ 中奇异，故在 $K_*$ 中仍为极限基数。两端后继相同这一步由[弱覆盖](MS_LOCAL_COVERING.md)提供。

沿用 [S 第 4–8 页](https://arxiv.org/pdf/math/9702205#page=4) 的局部后继集合 $\Gamma_\rho$。这是 $\rho^+$ 上的 club，层号 $\delta$ 属于其中时，$J_\delta$ 把 $\rho$ 看作最大基数。按原文在足够高处分类。若 $\nu\in\Gamma_\kappa$ 属提升情形，令
$$
 F=E_{\beta(\nu)},\quad \mu=\operatorname{crit}(F)<\kappa,\quad
 s=s(F),\quad \tau(F)=\kappa,\qquad j:K_*\longrightarrow W=\operatorname{Ult}(K_*,F).
$$
$\mu$ 在 $K_*$ 中可测，特别是极限基数。因为 $\kappa$ 是极限基数，$\mu^+<\kappa$。这里的基数运算都在 $K_*$ 中做。$F$ 是全扩张子，$W$ 与 $K_*$ 在 $\nu$ 以前的被动层一致，且 $\kappa\le j(\mu)$。最后一点只需短扩张子生成坐标的上界及 $\tau(F)=\kappa$。

对 $\Gamma_\mu$ 的一个尾段，写
$$
 i_\delta:N(\delta)\to Q_\delta,\qquad
 k_\delta:Q_\delta\to j(N(\delta)),\qquad
 k_\delta i_\delta=j\!\upharpoonright N(\delta).
$$
$N(\delta)$ 是 S 在 $\mu$ 的局部后继 $\delta$ 处取的编码结构。保留以下低层事实。

1. $J_\delta$ 的元素可作 $N(\delta)$ 中的实参。该编码层在首次投射到 $\mu$ 的前一级，未丢掉 $\delta$ 以下的载体。原文在第三型局部层专取未压扁的 $J_\delta$。特别是 S 第 9 页证明 (2)、(5) 时直接用 $J_\delta$ 中的代表函数。
2. $N(\delta)$ 的载体传递，大小至多 $\mu$。可由 $\mu$ 和有限标准参数的一级生成得到，第三型的专门选择亦有此大小。
3. 由 [S Lemma 1.1(1)–(3)](https://arxiv.org/pdf/math/9702205#page=8)，
   $$
    \kappa<\lambda_\delta=(\kappa^+)^{Q_\delta}
       =\operatorname{crit}(k_\delta)<\nu,\qquad \lambda_\delta\in\Gamma_\kappa .
    \tag{1.1}
   $$
   $k_\delta$ 的像恰由 $j(f)(a\cup s)$ 给出，其中 $f$ 是 $N(\delta)$ 中合法的有限元代表函数，$a\in[\kappa]^{<\omega}$。对只用部分 $s$ 的表示可补虚变量。$k_\delta$ 至少保持函数求值及序数测试。

有意把 (1.1) 与“$Q_\delta$ 是某个确定的前鼠编码结构”分开。上述三条不要求对例外的中间结构使用凝聚。

## 2　所有足够晚的指标都能越过给定的界

**引理 2.1。** 对每个 $\zeta<\nu$，存在 $h<\mu^+$ 使每个 $\delta\in\Gamma_\mu$、$\delta>h$ 都满足 $\lambda_\delta>\zeta$。

**证明。** 在 $\zeta$ 之上取 $\max(\kappa,\zeta)<\zeta'<\nu$。因为 $\nu$ 是局部后继，$J_\nu$ 的载体中有满射 $p:\kappa\to\zeta'$。由一致性，$p\in W$。在 $W$ 中 $\operatorname{tc}(\{p\})$ 的大小至多 $\kappa$，而 $\kappa\le j(\mu)$，所以
$$
 p\in H_{j(\mu^+)}^W=j(H_{\mu^+}^{K_*}).
$$
由 Dodd 参数的生成性取 $p=j(f)(a\cup s)$，$a\in[\kappa]^{<\omega}$。将 $f$ 的不在 $H_{\mu^+}$ 中的值改成 $\varnothing$。新函数的指定支撑值不变，因为 $p$ 已在目标的那个集合中。其定义域大小至多 $\mu$，每个值的遗传大小至多 $\mu$，故新 $f$ 本身也在 $H_{\mu^+}^{K_*}$。由可接受性 $H_{\mu^+}^{K_*}=J_{\mu^+}$ 的载体，故存在 $h<\mu^+$ 使其在每个 $\delta>h$ 的 $J_\delta$ 中。把 (1.1) 的起点也计入 $h$。

对每个这样的 $\delta\in\Gamma_\mu$，$p\in\operatorname{ran}(k_\delta)$。每个 $u<\kappa$ 都被 $k_\delta$ 固定，且对像中给定函数取值仍在像中，所以
$$
 \zeta'=\{p(u):u<\kappa\}\subseteq\operatorname{ran}(k_\delta).
$$
保序图的临界点恰好是其像遗漏的最小序数。由此 $\lambda_\delta\ge\zeta'>\zeta$。这里选的是满射的一个代表。若逐个为 $\zeta'$ 以下的序数选取代表，将要同时界住多达 $\kappa$ 个出现层，不能由 $\mu^+$ 正则性办到。$\square$

**推论 2.2。** 每个提升行 $\nu$ 都是 $\Gamma_\kappa$ 的积点，且 $\operatorname{cf}^{K_*}\nu=\mu^+$。

第一项由 (1.1) 和引理立即得到。第二项的上界由共尾像给出。若有长度小于 $\mu^+$ 的共尾列，则用正则性同时界住引理对这列各项所给的起点。再往后取一个 $\delta$，$\lambda_\delta<\nu$ 却严格超过整条共尾列，矛盾。这个计算没有用 $Q_\delta$ 的第三型补全，也没有先用 club 的连续性。

## 3　只为每个 $\mu$ 选一次下方指标

上节适用于任意一个作为工作基数的极限基数，因而也适用于 $\mu$。在 $\Gamma_\mu$ 上越过其自身的分类起点。每个**孤立点**都不属于 $\Gamma_\mu^{\rm lift}$，特别地不属于需要补全的 $\Gamma_\varnothing^\mu$。因为 $\Gamma_\mu$ 为无界集，其递增枚举在后继位置给出无界多个这样的点。

对每个 $\epsilon\in\Gamma_\mu$，用 §1 的大小与传递性在 $K_*$ 中取 $b_\mu(\epsilon)<\mu^+$，使 $N(\epsilon)$ 的整个载体是 $J_{b_\mu(\epsilon)}$ 的成员。递归取一列
$$
 I_\mu=\langle\delta_i^\mu:i<\mu^+\rangle
$$
由足够高的孤立点组成，且
$$
 \delta_i^\mu>
 \sup_{h<i}\max\{\delta_h^\mu,b_\mu(\delta_h^\mu)\}.
 \tag{3.1}
$$
每步只越过少于 $\mu^+$ 个界。取最小可用点即可。即使 $i$ 是极限，也要在该上确界之上再选**孤立点**，此列不必连续。于是对 $h<i$，
$$
 |N(\delta_h^\mu)|\subseteq J_{\delta_i^\mu}
             \subseteq |N(\delta_i^\mu)|.
 \tag{3.2}
$$
此式中的竖线表示载体。这样无须推定相邻两个局部后继的全部编码结构具有统一的包含关系。$I_\mu$ 只依赖于 $\mu$ 和已固定的层级，不依赖于上方选择了哪个 $F$。

## 4　选出的无界行和可读位置

固定一次提升。简写 $\delta_i=\delta_i^\mu$。取 $i_0<\mu^+$ 足够大，使 S 1.1 的各项在所有 $\delta_i$、$i\ge i_0$ 上可用。由式 (3.2)，较早的所有合法代表函数也是较晚层的成员。合法性只需固定的定义域、元数和函数图，不涉及最后谓词是否相同。故
$$
 h<i,\quad i_0\le h\quad\Longrightarrow\quad
 \operatorname{ran}(k_{\delta_h})\subseteq\operatorname{ran}(k_{\delta_i}),
 \qquad \lambda_{\delta_h}\le\lambda_{\delta_i}.
 \tag{4.1}
$$
第二项用像所遗漏的最小序数。由引理 2.1，
$$
 A_\nu=\{\lambda_{\delta_i}: i_0\le i<\mu^+\}
$$
无界于 $\nu$，且按首次出现位置计，序型至多 $\mu^+<\kappa$。

给定 $\xi\in A_\nu$，取第一次命中它的 $i$，记 $\delta=\delta_i$、$Q=Q_\delta$。$\delta$ 是 §3 选出的孤立点，故 [S 1.1(7)，第 8、11 页](https://arxiv.org/pdf/math/9702205#page=11) 给出
$$
 Q=N(\xi).
 \tag{4.2}
$$
这一步仍要用 S 1.1(6) 的健全性、坚固性及普通凝聚。我们用的是 (7) 明确允许的下方指标，没有在 $\delta\in\Gamma_\varnothing^\mu$ 时作同样断言。原始 $F$ 的参数 $s$ 可以为空。

## 5　把一次读取缩到有限参数

令
$$
 b=k_\delta^{-1}[s],\qquad q=i_\delta[p_1(N(\delta))].
$$
二者都是 $Q$ 中的有限序数列。由 $N(\delta)$ 的一级生成、$i_\delta$ 的共尾 $\Sigma_1$ 初等性及其固定 $\mu$ 以下序数，有
$$
 \operatorname{ran} i_\delta=\operatorname{Hull}^{Q}_1(\mu\cup q).
$$
证明同[截面计数引理 4.1](MS_TRACE_LISTS.md)。每个像点可用这些参数选出，反向每次成功的选值在源中有相应的成功值，故像已闭合。于是由 $(\xi,\mu,q)$ 先取 $Q=N(\xi)$，再取所述壳的逆坍塌就恢复 $i_\delta$。

对 $i_0\le h<i$，利用固定的 $I_\mu$ 取 $N(\delta_h)$。以 $a\in[\kappa]^{<\omega}$ 和其中合法的 $f$ 遍历各行，计算
$$
 T_h=\{i_\delta(f)(a\cup b):a,f\text{ 如上}\}\cap\xi .
$$
所有 $f$ 都在 $i_\delta$ 的定义域内，这是 (3.2) 的用途。因子等式给出
$$
 k_\delta\big(i_\delta(f)(a\cup b)\big)=j(f)(a\cup s).
$$
同时 $k_\delta$ 逐点固定 $\xi$ 以下序数，且不把其他点送到这些序数。因此
$$
 T_h=\operatorname{ran}(k_{\delta_h})\cap\xi,\qquad
 \lambda_{\delta_h}=\min(\xi\setminus T_h).
 \tag{5.1}
$$
最后一步用 $i$ 首次命中 $\xi$，从而所有早期 $\lambda_{\delta_h}<\xi$。由式 (4.1)，没有更晚的指标给出比 $\xi$ 小的值。故
$$
 A_\nu\cap\xi
    =\{\min(\xi\setminus T_h):i_0\le h<i\}.
 \tag{5.2}
$$
计算右侧时无需知道 $\nu,F,j$。固定 $\kappa,\xi$ 后，只要
$$
 \mu,\quad i_0,\quad i,\quad b,\quad q.
$$
前三项低于 $\kappa$，后两项在唯一的 $N(\xi)$ 上取有限列。这个结构大小至多 $\kappa$，故可能的截面至多 $\kappa$ 个。若并不想把无效参数做成程序，可以直接收集所有实际截面。为每个实际截面选一份上述参数，式 (5.2) 保证相异截面不可能选中同一份。

## 6　上推时只搬已经形成的集合

对 $\nu\in\operatorname{acc}(\Gamma_\kappa)$，壳行取 S 的 $B_{\rm hull}(\nu)$，将它的积点作为可读位置。若该行在 $K_*$ 中共尾度为 $\omega$，可直接略去。平凡行在 $K_*$ 中已有共尾 $\omega$ 列，在 $V$ 中绝不可能有共尾度 $\omega_1$。提升行取 §§4–5 的 $A_\nu$，将其自身所有点作为可读位置。壳行的截面由相容性唯一，提升行用 (5.2) 计数。对每个 $\xi<\theta$，把在 $\xi$ 允许读取的所有实际截面收成 $\mathcal B_\xi$。有 $|\mathcal B_\xi|^{K_*}\le\kappa$。

在 $V$ 中，$\theta$ 是正确后继。源 club 仍为 club。任一 $\operatorname{cf}^V\nu=\omega_1$ 的相关行在 $K_*$ 中共尾度必不可数，故已被处理。源的无界序列、可读位置及其无界性、每行的单射与截面等式均保留。因此成立[排程式 (7.1)](MAD_DEADLINE.md)，对 $V$ 中的 $\kappa$ 处排程和相遇族直接应用定理 7.1。

特别地，在 $\mathfrak b=\omega_1<\mathfrak s\le\aleph_{\omega_1}$ 时，正则前驱照用 Shelah 行，奇异前驱以上述方法过渡，所需的 $H_{\omega_1}(\kappa)$ 由原稿 3.1(ii) 给出。极限与最终高度的处理同[排程篇推论 5.1](MAD_DEADLINE.md)。这就把论文推论 1.5 的无 Woodin 应用归约到**后继正确性、S 的基本分类及 1.1 中的普通因子图结论**。

## 7　与完整弱方阵的分界

若硬要 $A_\nu$ 自身闭，在式 (3.1) 的极限位置就要加入新点。该位置的下方指标可能正属于 $\Gamma_\varnothing^\mu$。此时 (4.2) 不再由 S 1.1(7) 保证，原来在 [S 第 12 页](https://arxiv.org/pdf/math/9702205#page=12) 指出的初段条件障碍会重现。故本篇的计数只对指定可读位置作出。要保留完整弱方阵，可用[带第三型补全的路线](MS_TRACE_LISTS.md)。要保留宽度一的原稿引理 9.3，仍要独立证明[强方阵](MS_SQUARE.md)。

特别需要保留以下两处基础工作。S 1.1(1)–(3) 在最一般的下方指标仍要成立，§2 对原始提升行使用了它们，所需的是因子图而非补全后的标准前鼠。S 1.1(6)–(7) 在所挑出的普通下方指标仍要从可接受性、Dodd 坚固性和凝聚证明。省掉补全不意味着已经有了能替代这些定理的单测度模型。
