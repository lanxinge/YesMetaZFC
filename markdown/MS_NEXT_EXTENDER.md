# 同一被动层上两条合格行为什么必相同

[阶段定位篇 §4](MS_STAGE_TIMING.md) 要在原构造中认出一条通过背景测试的行。若此前已经选择了另一行，就要排除两个顶端不同的情况。下面使用 [Schlutzenberg，A premouse inheriting strong cardinals from $V$，§§3–4](https://arxiv.org/pdf/1506.04116#page=12)，简称 S。用 S 3.20 的迭代规则，次数按共同基数确定。该规则和[另一篇 §5](https://arxiv.org/pdf/1412.0085#page=65) 对混合型采用的规则有所不同。

## 1　精确的共同高度

在实际构造的同一个被动末阶段 $Q$，设两条合格行给出的结构为
$$
 M=(Q,E),\qquad N=(Q,F),\qquad
 \ell=\operatorname{Ord}\cap Q,\qquad \delta=\operatorname{lgcd}(Q).
$$
二者均已满足前鼠的初段条件。这里不接入[额外坐标篇](MS_EXTRA_COORDINATE.md)的临时顶端。用未压扁结构计 $\ell$，则两边以高度为端点计算出的 $\delta$ 后继都是 $\ell$，两边在它以前的被动层完全相同。

**第一、二型。** 对 $P=M$ 或 $N$，设 $A=F^P$，$c=\operatorname{crit}A$，$v=\nu(A)$。在 [Steel 2.9–11](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=14) 的零级语言中有 $v$。断言
$$
 \operatorname{Hull}_1^P(\delta)=P .
 \tag{1}
$$
先证壳含作为一个对象的 $\delta$。从 $v\ge\delta$ 起，若当前序数大于 $\delta$，壳内可选一个更小的序数以及从它到当前序数的满射。因为这是带当前参数的 $\Sigma_1$ 询问，且全层有解。取到的下一个序数仍不小于 $\delta$。没有无穷序数下降列，故必到 $\delta$。这一步不需把“是最大基数”写成 $\Sigma_1$ 公式。沿所取的各个满射，壳含 $v$ 以下所有序数。它也包含 $J_{(c^+)^P}$ 的每个元素，由 $(c^+)^P\le\delta$ 和低段规范编号得到。

对任一 $\xi<\ell$，有 $a\in[v]^{<\omega}$ 和低函数 $f:[c]^{|a|}\to c$ 使 $\xi=[a,f]_A$。其唯一值 $z$ 可按如下存在式取出。给出 $a\cup\{z\}$ 的排列及有限投影，检查其支撑上“$f$ 在 $a$ 坐标的值等于 $z$ 坐标”这一低表为正。另给出足够高的片段码见证该询问。见[两根篇式 (3.1)](MS_TWO_ROOTS.md)。所有低表均由 $a$ 的排列方式和 $f$ 计算，片段高度可由存在量词给出。因此 $z$ 也在壳内，全部序数都已取得。再用层的规范编号得式 (1)。

由式 (1) 对角化得 $\rho_1(P)\le\delta$。还有 $p_1^P\setminus\delta=\varnothing$。确实，若给出投射处一个缺失集合的定义所用参数中有高位，则将参数逐一代成式 (1) 的有限求值项。以这些项的有限低实参及公式号重新定义同一缺失集合，见证只用有限个存在块，仍为 $r\Sigma_1$。若原标准参数有高位，就会违反其字典序最小性。故 $\delta$ 以上的坚实性要求为空，式 (1) 给出 S 第 6 页所需的 $\delta$-健全性。这里没有推出 $\rho_1(P)=\delta$ 或 $P$ 完全健全。

**第三型。** $\delta=\nu(A)$，压扁域高 $\rho_0(P)=\delta$。用 S 3.1–2 的次数 $-1$，所需生成式即 $J_\delta$ 自身的规范编号。此时仍用原始高度 $\ell$ 核对共同后继。于是两边均满足 S 3.1，次数分别为 $0$ 或 $-1$。

## 2　好核心的因子图不可能落回同一高度

设 $(\delta,M,N)$ 在 S 3.20 的规则下为 $(\omega_1+1)$-可迭代。若 $E\ne F$，由 [S 4.1–3](https://arxiv.org/pdf/1506.04116#page=23)，交换两边后可设 $N$ 为第一或第三型，$M$ 的次数 $m\ge0$，且对 $c=\operatorname{crit}F$ 有核心逆图
$$
 \pi:H\to M,\quad \operatorname{crit}\pi=c,\quad
 \pi(c)\ge\delta,\quad
 H\parallel(c^+)^H=M\parallel(c^+)^M .
 \tag{2}
$$
$F\upharpoonright\delta$ 正是该图导出的片段。下面只用式 (2) 和这个片段等式，不再要求完整的好核心结论。

取 $i:N\to\operatorname{Ult}_0(N,F)$，按原始低函数计算。因 $\nu(F)=\delta$，对每个 $\xi<\ell$ 可选
$$
 \xi=[a,f]_F,\qquad a\in[\delta]^{<\omega},\qquad
 f:[c]^{|a|}\to c.
$$
这一点对第三型也成立。可在临界点后继处的低段求商，得到 $\ell$ 以内的全部序数。所有 $f$ 和有限个 $f$ 的等号及严格顺序表，按可接受性均在 $N\parallel(c^+)^N$，这个段由两边的共同底层及式 (2) 也在 $H$ 侧完全相同。定义
$$
 t(\xi)=\pi(f)(a).
$$
因为 $a\subseteq\delta\le\pi(c)$，有 $t(\xi)<\pi(c)$。若有两个不同代表，合并支撑，用导出片段相同检验等号，说明 $t$ 单值。同样检验严格顺序，得
$$
 t:\ell\longrightarrow\pi(c)\quad\text{严格递增}.
$$
但 $\pi(c)$ 是 $M$ 的一个内部序数，所以 $\pi(c)<\ell$。不可能。因而 $E=F$。

这个反证实质上用了**相同原始高度**。一般两只同后继的鼠可以有不同的更高部分，此时 $\pi(c)$ 未必小于对方顶端行号，不能据此排除 S 4.3 的一般好核心。

## 3　如何使用

若原构造在 $Q$ 上选择任一满足规定可数测试的合格行，只要证明两条都可以接在 $Q$ 后面并有[联合正规迭代](MS_TERMINAL_TREE.md)，前两节便给唯一性。若构造规则本身要求唯一才加入，则同样先证明任何两个候选相同，再由极大性得到加入。两种做法都不需要先把未选候选的完整核心当作构造中的下一阶段。这里用到 S 的双头分析和通常前鼠的低级公式、标准参数及序数编号定理。
