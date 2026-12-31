# 下密度趋近于零时，见证能统一吗

[标准模型专题](README.md) · [区间算术](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaScale.lean) · [共同命中](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaHit.lean)

## 两个端点定理

令 $A_n(x,y)=|\{j<n:x(j)=y(j)\}|/n$，$\rho(x,y)=\liminf_{n\to\infty}A_n(x,y)$。记

$$
\mathfrak d(p)=\min\{|G|:G\subseteq 2^\omega,\ \forall x\ \exists y\in G\ \rho(x,y)>p\}.
$$

对偶基数为

$
\mathfrak b(p)=\min\{|F|:F\subseteq 2^\omega,\ \forall y\ \exists x\in F\ \rho(x,y)\le p\}.
$

在 ZFC 中，对每个 $0<p<1/2$，

$$
\boxed{\mathfrak d(0)=\mathfrak d(p)=\mathfrak d(\ne^*,\,n\mapsto 2^{2^n}).}
$$

$
\boxed{\mathfrak b(0)=\mathfrak b(p)=\mathfrak b(\ne^*,\,n\mapsto 2^{2^n}).}
$

这排除了 [Nies 2019 年报告第 9 页](https://www.birs.ca/cmo-workshops/2019/19w5064/files/Andre%20Nies%201.pdf#page=9) 所问的两种严格分离。正阈值与双指数函数的等式见 [Monin 与 Nies，定理 4.5](https://arxiv.org/pdf/1712.00864#page=15)。以下证明直接补上零阈值所需的不等式。这里记录的是本次推导，未判定文献优先权。

**为什么需要另证。** 在某个固定族 $G$ 上，能对每个正阈值 $\epsilon$ 找到一个 $x_\epsilon$，对所有 $y\in G$ 有 $\rho(x_\epsilon,y)\le\epsilon$，单凭量词无法得出同一个 $x$ 可用于所有 $\epsilon$。一段够长的反相复制允许丢弃旧前缀，但每段若都比以前长越来越多，编码这些段需要的函数界会过快增长。下面的安排同时处理这两件事。

## 第一向，统一一个实数

令 $h(n)=2^{2^n}$。$\mathfrak d(\ne^*,h)$ 是使得对每个 $f\in\omega^\omega$ 都存在 $g\in D$ 与 $f$ 最终逐点不同的 $D\subseteq\prod_n h(n)$ 的最小势。其严格下界形式为

$$
|I|<\mathfrak d(\ne^*,h)
\ \Longrightarrow\
\forall (g_i)_{i\in I}\subseteq\prod h\
\exists f\ \forall i\ \exists^\infty n\ f(n)=g_i(n).
$$

该基数不可数，给可数族的每个成员预留一个无限子集就能共同命中。下文可将有限 $I$ 补到可数。

1. **放大。** 对非降界 $h$，上式右边蕴含把 $h(n)$ 换成 $h(2n)$ 后的同一命题。对一族 $g_i(n)<h(2n)$，将每对 $(g_i,g_j)$ 交错写入偶数位和奇数位。大小仍为 $|I|$。若一个共同命中者的偶数子列漏掉某个 $i$，且奇数子列漏掉某个 $j$，它就漏掉了 $(i,j)$。故至少一个子列对全族有效。迭代有限次可把 $h(n)$ 换成 $h(2^a n)$。这是该文引理 4.3 的一向。

2. **安排所有精度。** 令 $L(0)=0$，$L(k)=k+L(\lfloor k/2\rfloor)$，$N_k=2^{L(k)}$。由递推有 $k\le L(k)\le2k$，且对 $k\ge1$，

   $$
   L(k)-L(k-1)=1+v_2(k).
   $$

   将 $k=2^t(2j+1)$ 归到第 $t$ 排。区间 $[N_{k-1},N_k)$ 两两不交，第 $t$ 排的旧前缀比例恰为 $2^{-t-1}$。对每排固定的 $t$ 和 $j\ge1$，

   $$
   L(k)\le 2^{t+3}j,\qquad 2^{N_k}\le h(2^{t+3}j).
   $$

3. **同时命中。** 取任意 $|I|<\mathfrak d(\ne^*,h)$ 与 $y_i\in2^\omega$。对每个 $t$，把整个前缀 $y_i\upharpoonright N_{2^t(2j+1)}$ 编成一个小于 $2^{N_k}$ 的数。$j=0$ 可以填零。由前两步选出一个 $f_t$，对每个 $i$ 都在无穷多个 $j$ 命中相应编码。此处使用可数次见证选择。

4. **拼接为一个实数。** 在区间 $[N_{k-1},N_k)$ 上，把 $f_t(j)$ 解出的长度 $N_k$ 的字逐位取反并限制到该区间，超界时任填。任意补上第 0 位。所得 $x$ 对每个 $i$ 和每个 $t$ 都在无穷多个该排右端满足 $A_{N_k}(x,y_i)\le 2^{-t-1}$。于是所有 $\rho(x,y_i)$ 都是零。这甚至给出整段逐位相反的见证。

故 $\mathfrak d(\ne^*,h)\le\mathfrak d(0)$。另一方面 $\mathfrak d(0)\le\mathfrak d(p)$ 来自严格阈值的单调性，接上正阈值等式即得结论。

## 对偶向，统一一个族

写 $\mathfrak b(\ne^*,h)$ 为最小 $|F|$，其中 $F\subseteq\omega^\omega$，且每个 $z\in\prod h$ 都有某个 $f\in F$ 与它无穷多次相同。允许 $f$ 有超界值不影响最小势。若族可数，则第 $n$ 位只要避开前 $n$ 个成员就能得到一个反例。

固定见证族 $F$。沿用上述区间。**事先**对每一对 $f,g\in F$ 定义一条二进制列 $x_{f,g}$。在第 $t$ 排第 $j$ 格，用

$
u=t+3,\qquad n=2^u j+g(u)
$

作地址，将 $f(n)$ 解释成长度 $2^n$ 的二进制词。在 $[N_{k-1},N_k)$ 上逐位取反，$k=2^t(2j+1)$。当 $j\ge1$ 时，$N_k\le2^{2^u j}\le2^n$，所以这段落在词内。其他位置以及无效编码随意填入。此定义不读取目标。

对任意目标 $y$，按次序使用两次命中性质。

1. 取 $f\in F$，使 $A=\{n:f(n)=\operatorname{code}(y\upharpoonright 2^n)\}$ 无穷。
2. 对每个 $u$，把 $A$ 按模 $2^u$ 分类。选一个余数 $r(u)<2^u$，使 $2^u j+r(u)\in A$ 对无穷多个 $j$ 成立。因为 $2^u\le h(u)$，可选 $g\in F$，使 $g(u)=r(u)$ 对无穷多个 $u$ 成立。

每个猜对且 $u\ge3$ 的位置都给出一整排的无穷多次反相复制。猜对的排号无界已足够，所以 $\rho(x_{f,g},y)=0$。这证明

$
\mathfrak b(p)\le \mathfrak b(0)\le |F|^2=|F|=\mathfrak b(\ne^*,h)
$

（末式取最小见证族）。接上正阈值定理即得。这里的两步中，第二个目标 $r$ 可以依赖第一个命中者 $f$ 与 $y$。输出全族只用了事先列出的有序对。

## 量词审计

- Lean 的 `Hit_l.blocks_l` 证明整段结论，`Hit_l.common_zero_l` 证明严格下界形式的蕴含。指标类型只需满射到自身的平方。把它读作无限基数的等式，要用 ZFC 中 $|I\times I|=|I|$。
- 同一位不必满足所有候选的要求。一次编码命中若适用于多个 $i$，这些候选在该长度以前逐位相同。
- $t$ 固定后才取无限多个 $j$。没有声称同一列 $j$ 对所有 $i,t$ 有效。
- 对偶基数 $\mathfrak b(p)$ 要求存在固定族 $F$，对每个 $y$ 有**一个** $x\in F$ 满足 $\rho(x,y)\le p$。若按排分别选 $x_t\in F$，所有拼法可能已有连续统多个。第二步猜余数正是为了省去这次可数次幂。
- [同一论文问题 6.1](https://arxiv.org/pdf/1712.00864#page=27) 要求在给定图灵度以下找到一条序列，逐排存在的见证未必能由同一程序统一选取。这里不会推出那个可计算性结论。

- [GammaResidues](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaResidues.lean) 的 `HitsAll_l.pair_l` 核验二次命中。`dual_endpoint_l` 核验有理阈值的存在式双向等价，额外使用 $I\to I\times\omega$ 的满射以吸收每位有限名单的序号。
- [GammaEndpoint](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaEndpoint.lean) 的 `rational_endpoint_l` 独立核验单个实数的有理阈值等价。$\rho(x,y)\le a/b$ 在形式化中为对每个正整数 $k$，无穷多个 $n$ 满足 $kb\,n A_n(x,y)\le(ka+1)n$。$k=0$ 自动成立。这样包括永远从上方逼近的情况。任意实数 $p<1/2$ 可在上方选取有理 $q<1/2$，由 $0\le p<q$ 夹出两式。此实数推论和无限基数读法在纸面完成。

## 不依赖正阈值定理的复核

以下给出仓库里另一条从有限计数开始的路线。它也解释为什么可以把观测时刻任意选在段内。独立路线只用正阈值定理中所需的一向。

### 有限候选

取非负整数 $t$。对长度 $n$ 的词，称与 $X$ 相同的位数不超过 $tn/(2t+2)$ 为坏。存在仅依赖于 $t$ 的正整数 $c$，对每个正整数 $a$，可以列出 $M=2^a$ 个长为 $n=ca$ 的词，使每个 $X$ 的坏下标数都小于 $c+2$。允许重复，按下标计数。

**第一步，坏词比例。** 相同位赋权 $t+1$，不同位赋权 $t+3$，整词权重为各位权重之积。对均匀词平均为 $(t+2)^n$。有

$$
B=(t+1)^t(t+3)^{t+2}>(t+2)^{2(t+1)}=A.
$$

令 $w=(t+2)^2$，左边为 $(w-1)^t(t+3)^2$。由 $(1-1/w)^t\ge1-t/w$ 及 $w^2+t(t+3)^2<w(t+3)^2$ 可得。选 $K$ 使 $B^K\ge8A^K$，取 $c=2(t+1)K$。每个坏词权重至少为 $B^{Ka}$，所以坏词比例至多 $8^{-a}\le1/(2M^2)$。

**第二步，逐列选词。** 选了 $k$ 列后设 $u_k(X)$ 为坏下标数，$\Phi_k=\sum_X M^{u_k(X)}$。平均可选到下一列，使它对坏输入贡献的旧权重和至多 $\Phi_k/(2M^2)$。于是

$$
(2M-k-1)\Phi_{k+1}\le (2M-k)\Phi_k\quad(k<M).
$$

因此 $\Phi_M\le 2\cdot2^n<M^{c+2}$。没有输入能出现 $c+2$ 个坏下标。相应整数核验见 [GammaRates](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaRates.lean)、[GammaBalls](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaBalls.lean)、[GammaCube](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaCube.lean) 和 [GammaList](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaList.lean)。

### 任意前缀与整段

取 $t\ge1$，全局阈值设为 $t/(2t+4)$。以上候选表改用参数 $t+1$，坏段阈值为 $(t+1)/(2t+4)$。令 $s=4(t+1)$，$d=s(c+2)$。第 $m$ 组有 $s$ 个长为 $cd\,2^m$ 的段，重复写同一码字。该组可编码 $2^{d\,2^m}=h(m)^d$ 个消息。

若一对序列无穷多个前缀的一致率不超过全局阈值，则存在无穷多个完整坏段。否则令 $A$ 为最后一个坏段之后的固定切点。对充分大的前缀长度 $N$，当前段开始于 $U$，长为 $w$。此前 $s$ 段长度均至少 $w/2$，故 $sw\le2U$。记前 $N$ 位相同的数量为 $J_N$，则

$$
(2t+4)J_N \ge (t+1)(U-A) >
(t+1)(N-w-A)>tN
$$

其中最后一步用 $(t+1)w\le N/2$ 和 $N>2(t+1)A$。矛盾。第 $m$ 组从各段分别列出坏下标，拼成长度 $d$ 的候选表 $D_X(m)$。由此对每个 $f(m)<h(m)^d$ 都有

$$
A_N(X,E(f))\le t/(2t+4)\ \text{无穷多次}
\quad\Longrightarrow\quad
f(m)\in D_X(m)\ \text{无穷多次}.
$$

构造见 [GammaPartition](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaPartition.lean) 与 [GammaEndpoint](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaEndpoint.lean) 的 `decoder_l`。

### 从候选表回到单个函数

对任意 $p<1/2$ 先选 $t$ 使 $p<t/(2t+4)$。这一步留出的余量允许下极限从上面逼近。

- 若每个 $I$ 族都能被一条列同时压到下密度 $\le p$，给定任意 $I$ 族 $g_i<h$，把全部 $d$ 元组按位拼成 $h^d$ 内的消息，分别编码。对共同见证 $X$，每个元组都在无穷多层出现在 $D_X$。若第 $j$ 个候选的第 $j$ 个分量对某个 $g_{i_j}$ 只命中有限次，把这些反例组成一个元组。这个元组在每个候选位置只能有限次出现，矛盾。故某个分量对全族共同命中。这里 $d$ 固定，所取元组不改变无限指标基数，详见 [GammaTuples](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaTuples.lean)。
- 若固定的 $I$ 族能对所有目标压到下密度 $\le p$，则每个输入的 $d$ 个候选函数合起来命中每个 $f<h$。对给定目标，某一个候选位置会无穷多次命中。取整个族的全部候选只把族的大小乘以有限数 $d$。

两段结论分别接上第一向的逐排命中和对偶向的二次命中，得到同样的两个端点等式。这里不以既有论文的定理作为 Lean 假设。
