# 只改指定位置，能改出多少种答案

[标准模型专题](README.md) · [同时覆盖的分类](GammaSpectrum.zh.md) · [GammaWindow](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaWindow.lean) · [GammaPressure](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaPressure.lean) · [GammaScales](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaScales.lean)

按照用户所说的“炸弹”，预先指定允许改变的位置 $E\subseteq\omega$。原列 $X$，新列 $Y$ 必须满足 $X\triangle Y\subseteq E$。对二进制参照列 $R_i$，记 $C_n(X,R_i)$ 为前 $n$ 位一致数，$i\in T(X)$ 表示 $\liminf C_n(X,R_i)/n=0$。$R_0$ 恒为 1，其余 $R_i$ 是依次读取自然数二进制位是否为零的测试。

## 一、固定起点，答案恰好填满整个区间

令 $e(n)=|E\cap[0,n)|$，$c_i(n)=|\{k<n:k\notin E,\ X(k)=R_i(k)\}|$。定义

$$
 L_E(X)=\bigl\{i:\liminf_n(c_i(n)+e(n))/n=0\bigr\},\qquad
 U_E(X)=\bigl\{i:\liminf_n c_i(n)/n=0\bigr\}.
$$

则

$$
 \boxed{\{T(Y):X\triangle Y\subseteq E\}
   =\{B:L_E(X)\subseteq B\subseteq U_E(X)\}.}
$$

左边显然落在右边。反向的实质是所有方向共用一串位置。先用一次可数延长构造 $Z$。依次安排每个 $i\in U_E(X)$ 在每种精度下都有足够晚的成功时刻。已有前缀长 $m$，取足够大的 $n$ 使 $(m+c_i(n))/n$ 够小，在 $[m,n)\cap E$ 上反相复制 $R_i$。后续操作只延长前缀，所以 $T(Z)=U_E(X)$。

第二次修改沿用[精确交构造](GammaSpectrum.zh.md)，这次只在 $E$ 中操作。若 $n\in E$ 且它在 $E$ 内的秩为 $e(n)=p2^j(2r+1)$，只在 $j\notin B$ 且 $pC_n(Z,R_j)\le 2n$ 时改为 $R_j(n)$。令输出为 $M^E_{B,p}Z$。对任意 $p\ge16$，

$$
 T(M^E_{B,p}Z)=L_E(Z)\ \cup\ (B\cap T(Z)),\qquad
 p\,|(M^E_{B,p}Z\triangle Z)\cap n|\le e(n).
$$

沿 $E$ 的秩计数，前缀中只有 $e(n)/p$ 个可能触发点，编号 $\ge k$ 的触发点至多 $e(n)/2^k$ 个，故原来的保留论证仍成立。若禁用编号 $j$ 在输出中仍有下密度零，令 $z(n)$ 为输出在该方向上的一致数。它至少是 $c_j(n)$。每通过第 $r$ 个预留位置就已达到 $r+1$ 次一致，故 $e(n)\le p2^j(2z(n)+1)$。沿 $z(n)/n\to0$ 的子列即得 $j\in L_E(Z)$。而 $L_E(Z)=L_E(X)$，证毕。

注意任意小的固定正比例约束只用于**第二次**筛选，第一次达到上界可能用掉全部权限。若只要求在 $T(X)$ 内删去可删的方向，就不需要第一次延长。

## 二、允许选择起点后，只有两个层次

对固定 $E$，以下命题等价。

1. 存在 $X,Y,W$，$X\triangle Y\subseteq E$，使 $X,W$ 的下极限一致率为零而 $Y,W$ 的为正。这里 $W$ 可以是任意二进制列。
2. 存在正整数 $p$，使 $D_p=\{n:n\le p\,e(n)\}$ 上密度为 1。
3. 存在固定 $\delta>0$，对每个正整数 $L$，在任意远处可找到 $[a,La]$，使该区间内所有 $n$ 都有 $e(n)\ge\delta n$。
4. 存在固定 $\epsilon>0$，使那些 $E$ 在 $[2^k,2^{k+1})$ 内比例至少为 $\epsilon$ 的块编号 $k$ 构成分段有界隙集。即存在 $d$，任意长的某些区间内，每个长度 $d$ 的子区间都遇到这样的编号。
5. 存在同一个 $X$，原先 $T(X)=\omega$。对每个 $B\subseteq\omega$ 和每个 $p\ge16$，可以只改 $E$ 中的位，在每个前缀内至多动其中的 $1/p$，使 $T(Y)=B$。

**从一次改变到完整能力。** 若 1 成立，则有 $q$ 和 $b$ 使充分晚的 $m\ge b$ 满足

$$
 m<q C_m(Y,W)\le q(C_m(X,W)+e(m)).
$$

当 $m<n$ 且 $m\notin D_{2q}$ 时，有 $m<b$ 或 $m<2q C_n(X,W)$。可见 $D_{2q}$ 的补集在 $X$ 的成功时刻上比例趋零。

反过来，先取一个 $T(V)=\varnothing$ 的背景列（全权限精确交取空）。仅用 $D_p$ 作为编辑位置，则每个参照方向在不可改处的一致位数都能沿子列压到零。由第一节可构造 $X$ 与 $V$ 仅在 $D_p$ 上不同，且 $T(X)=\omega$。另一方面 $|D_p\cap n|\le p\,e(n)+1$。若 $i\in L_E(X)$，沿同一子列，$X$ 的一致率和 $e(n)/n$ 都趋零，所以 $V$ 也会命中 $i$，矛盾。因此 $L_E(X)=\varnothing$，对 $X$ 直接做第二次筛选即得 5。5 显然蕴含 1。这里 $D_p$ 只用于选择起点，实际操作权限仍为 $E$。

**从前缀到块。** 若在某些极长前缀 $[0,N)$ 内 $D_p$ 的补集小于 $N/(4(L+1))$，取 $a=\lfloor N/(L+1)\rfloor$。对 $a\le m\le La$，有 $m\le p\,e(m)+1+|[0,N)\setminus D_p|$，所以 $m\le2p\,e(m)$。反向在 $N=La$ 处，补集比例至多 $1/L$。

若 3 成立，取 $2^d\ge 2/\delta$。在足够长的连续二进制尺度上，每个 $2^{i+d}$ 以前至少有 $\delta 2^{i+d}$ 个可改位，扣掉最初 $2^i$ 个位置，剩下 $d$ 个块中必有一块达到 $\delta/2$。反过来，内有比例 $\epsilon$ 的块若在任意长的尺度区间内每隔至多 $d$ 块出现一次，则在这些区间去掉头部 $d$ 块后，前缀比例不低于 $\epsilon/2^{d+1}$。

故完全无效的位置集构成理想。向下闭显然，两批位置可分两次修改，若每批对任何原列、任意目标都无法改变零判定，其并也无效。由第 4 项，它正是那些在每一正阈值下，稠密块编号都属于 [Brown 理想](https://arxiv.org/pdf/2512.07711#page=3) 的集合。

## 三、相同上下密度，完全相反的能力

令 $N_k=2^{2^k}$。两组权限都满足下密度零、上密度 $1/2$。

- $E_0=\bigcup_k[N_k,2N_k)$。在 $N_k$ 处前面各段的总长度为 $o(N_k)$，到 $2N_k$ 处达到局部峰值 $1/2+o(1)$。稠密块编号只有 $2^k$，间隙趋于无穷。因此它对任何序列、任何目标都保留零判定。
- $E_1$ 在每个 $[N_{2k},N_{2k+1})$ 内只准改偶数位，其他处全不准改。开放段末的前缀密度趋向 $1/2$，关闭段末趋向零，稠密块编号含任意长的连续区间。因此存在同一个起点可任意指定整张参照表的答案。

原始的每轮修改权限总数只保留一部分信息，关键还包括这些权限能在多长的乘法区间上持续有效。这里“存在一个起点”的结论不能换成“对每个起点”。后者对所有 $B$ 成立，当且仅当 $\overline d(E)=1$ 且 $\underline d(E)>0$。充分性由区间公式立即推出，必要性分别在 $X=R_0$ 和 $X=\neg R_0$ 上测试。

## 四、零阈值确实特殊

取任意 $0<p<1$。如果把判定换成 $\liminf C_n(X,W)/n\le p$，保持所有输入答案的权限集恰为自然密度零集。充分性由一致数的改变量不超过 $e(n)$ 得出。

若 $\overline d(E)=\delta>0$，取有理数 $p<q<1$ 使 $q(1-\delta)<p$。考虑密度 $q$ 的周期集的所有不同相位。每个位置在这些相位中的出现比例为 $q$。沿 $e(n)/n\to\delta$ 的子列，每次至少有一个相位 $A$ 满足 $|A\cap E\cap n|\ge q e(n)$。有限抽屉给出一个固定相位在无穷多个这样的时刻成功。因此 $A$ 的密度为 $q>p$ 而 $A\setminus E$ 的下密度小于 $p$。令这两个集合为同一个目标的一致位集即可。

所以两个基数在 $[0,1/2)$ 恒定，能保持所有判定的编辑权限却在 0 处发生跳变。这是只记录最小族大小会漏掉的具体信息。

## 核验范围

[GammaExclude](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaExclude.lean) 和 [GammaKeep](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaKeep.lean) 处理任意权限内的按秩修改。[GammaWindow](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaWindow.lean) 的 `interval_l`、`simultaneous_l` 核验区间和共同起点。[GammaPressure](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaPressure.lean) 的 `dichotomy_l` 与 [GammaScales](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaScales.lean) 的 `dyadic_iff_l`、`sustained_iff_l` 核验第二节五个命题的整数形式。后两节的例子和正阈值论证首先在纸面推导。
