# 任意有限清单通过之后，还能隐藏哪些差异

[标准模型专题](README.md) · [密度端点](Gamma.zh.md) · [沿指定位置修改](GammaWindow.zh.md) · [GammaSpectrum](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaSpectrum.lean)

一条二进制列 $X$ 覆盖目标 $Y$，指二者前缀一致率的下极限为零。记一致位数为 $C_n(X,Y)$，把这个关系简写为 $Z(X,Y)$。取补即可把它读作任意精确的前缀模仿。所有集合都在通常的自然数上。

## 先控制规模

令 $\mathfrak b(0)$ 为使每个目标都有见证的最小族大小。把“每个目标”换成“每一张可数目标清单”，且整张清单必须共用一个见证，最小规模仍为 $\mathfrak b(0)$。各目标可以有不同的成功时刻。比如全零列和全一列对任何同一时刻的一致率之和为 1，不可能共用趋零的时刻。

证明沿用[二次命中](Gamma.zh.md)。令 $h(n)=2^{2^n}$。将清单中前 $b_n=2^{\lfloor n/2\rfloor}$ 个目标各自的前 $b_n$ 位编入一个小于 $h(n)$ 的数。取最小命中族内的 $f$ 命中无穷多个这样的方阵。再用同一族内的 $g$ 猜保留无穷多次命中的模 $h(u)$ 的余数。对猜对的 $u=t+6$，无穷多个 $j\ge1$ 在 $n=h(u)j+g(u)$ 处命中方阵。将第 $t$ 排分给前 $2^t$ 个目标，令

$$
 k=2^t\bigl(2(2^t j+m)+1\bigr),\qquad 0\le m<2^t.
$$

在 $[N_{k-1},N_k)$ 中反相复制第 $m$ 个目标。由 $L(k)\le 2^{2t+4}j\le\lfloor n/2\rfloor$ 可知 $m<k<N_k\le b_n$。每次猜对一排，该排负责的全部目标都有无穷多次成功。见 [GammaBatch](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaBatch.lean)、[GammaCountable](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaCountable.lean)。

于是 $\operatorname{cf}(\mathfrak b(0))>\aleph_0$。若把一个最小的清单覆盖族写成可数个更小子族的并，每个子族都遗漏一个目标，合成清单便矛盾。另一个端点 $\mathfrak d(0)$ 也有不可数共尾数，证明是把小族的可数并分配到 $2^m(2j+1)$ 的各排，分别放大后拼接。见 [GammaCofinality](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaCofinality.lean)。

## 同一最小规模上的严格层级

分别记 $H_m(F)$ 为 $F$ 能同时覆盖任意 $m$ 个目标，$H_\omega(F)$ 为它能同时覆盖任意可数清单。对每个正整数 $m$，有大小恰为 $\mathfrak b(0)$ 的族满足 $H_m$ 却不满足 $H_{m+1}$。另有同样大的单一族满足全部有限 $H_m$ 却不满足 $H_\omega$。同样大小也可以做到 $H_\omega$。

具体构造与核验见 [GammaPairs](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaPairs.lean)、[GammaQuota](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaQuota.lean)、[GammaSimultaneous](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaSimultaneous.lean)。以下给出一个同时推出所有分离的更强分类。它解释为什么只记一个基数会丢掉几乎全部组合信息。

## 完整分类

固定可数个参照列 $R_0,R_1,\ldots$。$R_0$ 恒为 1，$R_{j+1}(n)$ 读 $n$ 的第 $j$ 个二进制位是否为 0。令

$$
 T(X)=\{i:Z(X,R_i)\},\qquad
 \mathcal P_F=\{A\subseteq\omega:\exists X\in F,\ A\subseteq T(X)\}.
$$

**定理。** 要求 $F$ 逐个覆盖全部二进制目标。则 $\mathcal P_F$ 恰好可以是任意包含所有单点的向下封闭族 $\mathcal P$。达到指定 $\mathcal P$ 的最小规模为

$$
  \boxed{\max\bigl(\mathfrak b(0),\operatorname{cof}(\mathcal P,\subseteq)\bigr).}
$$

而且这个最小规模的 $F$ 可以一次满足所有有限阶的最优性要求。对每个 $m$，它满足 $H_m$ 当且仅当 $\mathcal P$ 包含每个大小至多 $m$ 的编号集。

**例子。** 取 $\mathcal P=[\omega]^{\le m}$、$\mathrm{Fin}$ 或 $\mathcal P(\omega)$，共尾数分别至多可数、可数、1。头两者给出上面的严格分离。第三者可以使用最初的可数清单覆盖族。也可取任意含 $\mathrm{Fin}$ 的理想。不要求 $\mathcal P$ 对有限并封闭。若对族的规模不再取最小，所有情形都能用同一个连续统大小的指标集列出，允许重复。

### 两个需要检查的事实

参照列的符号内积在任意前缀上满足 $|\langle R_i,R_j\rangle_n|<2^{i+j}$（把位转成 $\pm1$，$i\ne j$）。因此对任意 $X$，

$$
 n\le 2^{i+j}+2C_n(X,R_i)+2C_n(X,R_j).
 \tag{1}
$$

这是因为参照列不同时，$X$ 必与其中一条一致。见 [MaskSigns](../../../YesMetaZFC/Model/SetTheory/Supertasks/MaskSigns.lean) 和 [GammaSimultaneous](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaSimultaneous.lean)。

对 $p\ge16$，设计从 $X$ 到 $M_{B,p}X$ 的修改。在位置 $n=p2^j(2r+1)$，若 $j\notin B$ 且 $p C_n(X,R_j)\le 2n$，便把该位设成 $R_j(n)$，其余照旧。所有判断都读取原始 $X$，互不依赖。修改位数在每个前缀不超过 $n/p$。

1. **精确交。** $T(M_{B,p}X)=T(X)\cap B$。
2. **每个目标至多需要保留一个编号。** 若 $Z(X,Y)$，则有 $i$ 和 $p_0$，对所有包含 $i$ 的 $B$ 和所有 $p\ge p_0$，都有 $Z(M_{B,p}X,Y)$。

### 证明两个事实

先看禁用的 $j$。到第 $r$ 个检查位置（从零计数）结束，新序列对 $R_j$ 至少已有 $r+1$ 个一致位。若触发，就在上次基础上多一位。若未触发，原一致位数超过 $2n/p$，以往损失至多 $n/p$，余下超过 $n/p\ge r+1$。检查位置等距，所以下密度为正。

以下估计处理所有需要保留的方向。若对某个固定 $w$，任给 $k$ 都能沿任意大的 $n$ 取得 $v\ge0$，使 $(C_n(X,Y)+v)/n$ 任意小，并且

$$
  m\le v+w C_m(X,R_j)\qquad(m<n,\ j<k,\ j\notin B),
  \tag{2}
$$

那么只要 $p\ge 4w$，前 $k$ 个方向的触发位置全都不超过 $2v$。其余触发位置均为 $2^k$ 的正倍数。新一致位数至多为 $C_n(X,Y)+2v+1+n/2^k$。先选 $k$ 再选 $n$，即得所需的下极限零。

对允许方向 $i\in B$，若 $Z(X,R_i)$，取 $Y=R_i$，由 (1) 得 (2)，其中 $w=2$，$v=2^{i+k}+2C_n(X,R_i)$。反过来，若新序列 $Z'=M_{B,p}X$ 覆盖 $R_i$，对 $Z'$ 使用同一估计。再用 $C_m(Z',R_j)\le C_m(X,R_j)+m/p$，可把 (2) 中的 $w,v$ 换为 $4,2v$，右侧保留原序列 $X$。因此修改数在这些前缀上也能任意小，原序列同样覆盖 $R_i$。精确交得证。

对任意 $Z(X,Y)$，记 $s_i=\liminf_n(C_n(X,Y)+C_n(X,R_i))/n$。

- 若某个 $s_i=0$，只须保留 $i$，仍用 (1) 和刚才的 $w,v$。
- 若全为正且下确界为零，给定 $k$ 可在 $i\ge k$ 中取 $s_i$ 任意小。仍用 (1)，先固定 $i$ 再取充分大的成功时刻，使 $2^{i+k}/n$ 也足够小。此时无需保留任何特定的方向。
- 若下确界为正，取统一的 $w$ 使 $1/w<\inf_i s_i$。对前 $k$ 个方向取共同的起点 $b$。在 $b\le m<n$ 时，$m\le w(C_n(X,Y)+C_m(X,R_j))$。取 $v=b+wC_n(X,Y)$ 即可。

这也解释了为什么不能把逐个正的下极限直接换为统一正下界。中间一种情形需要另行处理。核验见 [GammaExclude](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaExclude.lean)、[GammaKeep](../../../YesMetaZFC/Model/SetTheory/Supertasks/GammaKeep.lean) 的 `intersection_l`、`one_needed_l`。

### 完成分类

下界是定义的直接后果。所有 $T(X)$ 构成 $\mathcal P_F$ 的共尾族，逐个覆盖又要求至少 $\mathfrak b(0)$ 个见证。

对上界，取最小的可数清单覆盖族 $F_0$，以及 $\mathcal P$ 的最小共尾子族 $\mathcal B$。列出所有 $M_{B,p}X$，其中 $B\in\mathcal B,\ X\in F_0,\ p\ge16$。精确交保证没有越界。$F_0$ 中某个点同时覆盖全部 $R_i$，对它做精确交，可以实现每个 $B\in\mathcal B$。

现在固定任意 $m$ 个目标。取同时覆盖它们的 $X\in F_0$。第二个事实只要求保留至多 $m$ 个编号。若 $\mathcal P$ 包含全部这样的编号集，选一个包含它们的 $B\in\mathcal B$，再取足够大的公共 $p$，就保留了全部目标。反向只要测试参照列本身。证毕。

### 有限与无限的差距

$\mathcal P_F$ 可以与 $\mathrm{Fin}$ 在每个有限清单上完全相同，却在无限清单上按任何含有限集的理想分化。这里比较的是存在某个成员同时覆盖一批目标。各个成员亲自知道什么、见证能不能按统一算法求出，是另外的问题。另见[模型论的读出集合](../Spectra.zh.md)，那里理想来自跨模型的读出条件。两边出现相同的序结构，本页的证明完全在标准自然数上完成。
