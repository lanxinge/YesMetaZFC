# 厚壳坍塌、完整堆栈与指定长度的定义壳

这里 $W$ 是[构造数组](MS_ARRAY.md)在没有最大基数时的输出。写 $S=S(W)$，$\theta=\operatorname{ht}S$，厚集用固定正则 $\chi<\Omega$。取[堆栈共尾度](MS_STACK_TOP.md)给出的 $\operatorname{cf}^V\theta\ge\Omega$ 和一个强厚集。沿用[被动堆栈篇](MS_PASSIVE_STACK.md)的集合论。目标是 [JS 4.25、4.27](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=16) 在本题的具体用法。下文给 $H^S(\Gamma)$ 增加额外生成参数时，$\Gamma$ 仍需包含一个强厚集。

## 1　厚壳在 $\Omega$ 以下共尾

设 $e:N\cong H^S(\Gamma)\prec S$。则 $N$ 的高度在外部共尾度至少为 $\Omega$。若 $H^S(\Gamma)\cap\Omega$ 有界，$N$ 会有一个严格小于 $\Omega$ 的最大基数。每个较低序数由这个最大基数枚举，所以 $N$ 的高度恰为 $\Omega$。

这就给出一只 collapsing weasel。为核对可迭代性，先将任一真可数原像经 $e$ 送进 $S$。在 $S$ 上取含全体这些资料的反射壳，坍为 $W\parallel\lambda$。它有共尾多的被动投射标记且投射不低于自身高度，因它是 $S$ 的初等原像。于是按[阶段定位 §3](MS_STAGE_TIMING.md)确为原构造的被动阶段。此处只需标记、壳的投射下界和由构造高度的正则性得到的上确界界限。即使 $W$ 在 $\lambda$ 有活动行，取的也是加行**以前**的阶段。故可在该阶段实现可数原像，再用[短树分支](MS_BRANCH_ABSOLUTENESS.md)和[正则长度终点](MS_LONG_BRANCH.md)。$N$ 没有 Woodin，由 $S$ 传递。$S$ 在最大基数没有 Woodin 见被动堆栈篇，较小的候选则由 $W$ 的无 Woodin 性及不增添有界子集排除。

由[稳定化](MS_STABILIZE.md)及[长比较 §4](MS_LONG_END.md)，这与 $W$ 的存在矛盾。故 $H^S(\Gamma)$ 在 $\Omega$ 以下共尾。其序型为 $\Omega$，$e(\Omega)=\Omega$，$W'=N\parallel\Omega$ 是一个 mini-universe，$e\upharpoonright W':W'\to W$ 完全初等。$W'$ 的可数根可直接送入 $W$。$N$ 的每个投射标记经 $e$ 送进 $S$ 的同类标记，把可数原像图后接该限制就知它可数可迭代。故 $N\unlhd S(W')$。

## 2　为什么已经取满

若 $N$ 严格短，令 $P$ 为 $S(W')$ 中在 $N$ 上的第一只投射到 $\Omega$ 的段，记其内部 $\Omega$ 后继为 $\operatorname{ht}N$，允许为高度。存在性用共尾投射标记。若 $\rho_0(P)=\Omega$，则 $P$ 为第三型、顶行在 $\operatorname{ht}N$。[Steel 2.9](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=14) 会给出该高度的共尾度等于某个 $\Omega$ 以下后继的外部共尾度，矛盾。若第一、二型且 $\rho_1(P)=\Omega$、顶行临界点小于 $\Omega$，用[延拓篇式 (2)](MS_STACK_MAP.md) 的同一有界成功包证明，仍矛盾。

取含 $P,N,e,W',W,S$ 的 $X$，记逆图 $\pi:H\to H_\Theta$、$\alpha=X\cap\Omega$。取 $\alpha$ 为两根的极限基数。则 $P_\alpha\triangleleft W'$，$N_\alpha$ 为它的 $\alpha$ 后继被动段。$P_\alpha$ 是其上第一只投射段，因为任何更早的这种投射都会坍缩该后继。上一段已经排除[截段篇 §1](MS_STACK_CUT.md)中需要额外连续性的所有可能，故可直接对 $i=e\upharpoonright W'$ 作那里的计算。

由 $e$ 的像在 $\theta$ 共尾，$S$ 由 $e[N]$ 和 $\Omega$ 以下的点生成。具体地，任一对象在一层 $e(J_\xi)$ 中，取 $N$ 内从 $\Omega$ 到这一层原像的满射即可。坍塌后，$\bar e:N_\alpha\to S_\alpha$ 将 $\alpha$ 送到 $\alpha$，同样生成 $S_\alpha$。故
$$
 \operatorname{Ult}(N_\alpha,E_i\upharpoonright\alpha)=S_\alpha .
$$
原图 $i$ 在 $\alpha$ 处可能不连续，等式只查 $\alpha$ 以前的表。由截段篇得 $S_\alpha$ 上实际的投射段 $Q\triangleleft W$。因 $P_\alpha$ 及低图在 $H$ 中，截段篇 §4 的正向计算给出 $Q\in H$。该壳含判断真可数原像所需的全部小策略，故 $Q$ 在 $H$ 内可数可迭代。这样延长了 $S_\alpha=S(W\parallel\alpha)^H$，矛盾。因此
$$
 N=S(W').
$$

## 3　把强厚点拉回

取 $\Gamma$ 内的强厚集 $C$，于是 $C\subseteq\operatorname{ran}e$。$e^{-1}[C]$ 在 $N$ 中的高度上无界。对其一条严格递增的 $\chi$ 列，像的上确界属于 $C$，故也在值域中，其原像由保序性恰为原列的上确界。在该点 $e$ 连续。内部共尾度不承载总行的判断也由初等性拉回。于是 $e^{-1}[C]$ 强厚。

对 $W'$ 的任一强厚集 $D$，先交 $e^{-1}[C]$ 再送出，得到 $W$ 的强厚集。故 $e^{-1}[\operatorname{Def}^W]$ 中的每个元素都在 $\operatorname{Def}^{W'}$。下文使用[壳性质的证明](MS_MIN_IMAGE.md)时，只需 §§1–3，尚不要求已有 $\chi$ 长的定义壳。

## 4　先证明壳性质，再固定低序数

按[最小实现像与壳性质](MS_MIN_IMAGE.md)取得 club 多个 $\alpha$ 使任意 $H^S(\alpha\cup\Gamma)$ 的传递坍塌含 $W$ 的全部 $\alpha$ 子集。现在用[厚壳的平稳取表](MS_STATIONARY_CERTIFICATE.md)及其中的临时行论证，得到 $\operatorname{otp}(\operatorname{Def}^W\cap\Omega)\ge\chi$。

令 $D_0$ 为上述有序集的前 $\chi$ 项。在 $\sup D_0+1$ 以下，对每个不在定义壳中的序数取一份省略它的强厚集壳，将这些集合相交得 $\Gamma_0$。$\chi<\Omega$，故只取了少于 $\Omega$ 项的交。此时 $H^S(\Gamma_0)\cap\Omega$ 的前 $\chi$ 项正是 $D_0$。对此壳用前面三节，其坍塌图 $e_0:S(W_0)\to S$ 满足
$$
 \chi\subseteq\operatorname{Def}^{W_0},\qquad
 e_0\upharpoonright W_0:W_0\longrightarrow W .
$$
第二张箭头同时给出了进入实际构造输出的图。这里没有从 $\operatorname{otp}(\operatorname{Def}^W\cap\Omega)\ge\chi$ 直接断言原来的 $W$ 已逐点定义所有低序数。
