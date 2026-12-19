# 在同一子列上使可数多个几乎不交集都越来越宽

接[三角阵归约](MAD_BLOCK_REDUCTION.md)。这里不作方阵假设，也不要求 $\mathfrak a_*>\aleph_1$。核心是同时利用两种正性。一个成员要在许多列上变宽，删去它以后整批列还要逃过一切有限支撑。

设 $C_n$ 为两两不交的非空有限集，$Q\subseteq\bigcup_n C_n$，$\mathcal H$ 是两两交有限的无限族，$|\mathcal H|<\min(\mathfrak a,\mathfrak d)$。记
$$
 R(n)=R\cap C_n,\quad R\restriction B=\bigcup_{n\in B}R(n),
 \qquad L=I(\mathcal H)+J_C .
$$
称 $R$ 有余量，若 $R\notin L$。换言之，去掉任意有限多个成员的并后，列宽仍无界。假定 $Q$ 有余量。

**二择。** 或者 $Q$ 有一个宽度无界的子集与每个 $H\in\mathcal H$ 的交都宽度有界，或者存在无限列集 $D$ 及互异 $H_i\in\mathcal H$，使
$$
 \lim_{n\in D}|Q(n)\cap H_i|=\infty\quad(i<\omega). \tag{1}
$$
若排除了第一种情况，还可以使原族在 $Q\restriction D$ 上每个有限支撑之外的余量沿 $D$ 趋于无穷。事实上这是式 (1) 的直接推论，取一个未列入支撑的 $H_i$ 即可。

## 1　一步中必须有一个能留下余量的成员

以下排除第一种情况。给定有余量的 $R\subseteq Q$，记
$$
 B(H,k)=\{n:|R(n)\cap H|\ge k\}.
$$
断言存在一个 $H$，对每个 $k\ge1$，$R\restriction B(H,k)$ 都有余量。

反设没有。给每个 $H$ 取 $k_H$、有限族 $F_H\subseteq\mathcal H$ 和自然数 $m_H$，使
$$
 n\in B(H,k_H)\ \Longrightarrow\
 |R(n)\setminus\bigcup F_H|\le m_H. \tag{2}
$$
先从 $R$ 中取一列不同的列号 $T$，在其上 $|R(n)|\to\infty$ 且 $R\restriction T$ 仍有余量。对每个有限 $F$ 和 $j$，记 $f_F(j)$ 为首个 $n\ge j$ 使 $|R(n)\setminus\bigcup F|\ge j$。取一个不被任何 $f_F$ 最终支配的 $g$，置
$$
 T=\bigcup_{j\ge1}\{n:j\le n\le g(j),\ |R(n)|\ge j\}.
$$
每个 $F$ 在无限多个 $j$ 留下了见证。每个 $j$ 只添有限多列，故宽度趋于无穷。

在 $T$ 上取
$$
 D_H=\{n\in T:|R(n)\cap H|\ge\sqrt{|R(n)|}\}.
$$
使用平方根只因它趋于无穷且相对宽度趋零。由式 (2) 得三点。

* 若 $D_H\cap D_K$ 无限，则 $K\in F_H$。否则 $K\cap\bigcup F_H$ 有限，足够晚的共同列上 $K$ 在 $R$ 内只能占至多 $m_H$ 个点，矛盾。故每个 $D_H$ 只与有限多个别的 $D_K$ 有无限交。
* 每个无限 $X\subseteq T$ 与某个 $D_K$ 有无限交。否则先对 $R\restriction X$ 用第一种情况已被排除，取 $H$ 使其在 $X$ 上的交宽度无界。沿一个子列使交宽度趋于无穷，特别最终都在 $B(H,k_H)$ 中。式 (2) 的固定有限族在这些列上合计覆盖至少 $|R(n)|-m_H$ 个点。至少一个成员在无限多列上超过平方根门槛。
* 不存在有限多个 $D_H$ 覆盖模有限的 $T$。否则各自套式 (2)，并起有限多个 $F_H$，就把 $R\restriction T$ 的余量消掉了。

把 $\mathcal H$ 良序化。从每个 $D_H$ 去掉所有排在它前面、与它有无限交的 $D_K$，这些集合只有有限多个。余下各集两两有限交。任一无限 $X\subseteq T$ 若原先第一次被 $D_H$ 无限命中，删除时只损失 $X$ 的有限多个点。因此剩下的无限集组成普通 MAD 族。第三点排除它为有限族。其大小不超过 $|\mathcal H|<\mathfrak a$，矛盾。

## 2　保持余量再选下一项

对 §1 给出的 $H$，每个
$$
 R_k=(R\setminus H)\restriction B(H,k)
$$
仍有余量，因为加回 $H$ 不会使一个 $L$ 中的集合变成 $L$ 外的集合。对每个有限 $F$ 令 $f_F(k)$ 为首个 $n\ge k$ 使 $|R_k(n)\setminus\bigcup F|\ge k$。再用一次 $\mathfrak d$ 选 $g$，取
$$
 S=\bigcup_{k\ge1}\bigl(B(H,k)\cap[k,g(k)]\bigr).
$$
则 $S\subseteq^* B(H,k)$ 对每个 $k$ 成立，且 $(R\setminus H)\restriction S$ 仍有余量。这里用的是对**每一个**有限支撑都留下无限多个好列，各支撑的好列可以不同。

从 $R=Q$ 开始反复使用。每一步都将 $S$ 限在前一次的列集内，且从 $R$ 删除这一次的 $H$。新选成员必与以前不同。得到递减的无限列集 $S_i$。逐次在 $S_i$ 取一枚更大的列号 $n_i$，还可要求对 $j\le i$ 各有至少 $i+1$ 个 $H_j$ 的点，且这些有限多组点两两不交。每步只需忽略有限多列。于是 $D=\{n_i:i<\omega\}$ 满足式 (1)。

## 3　从列宽到局部有限图

把 $Q$ 换成符合第一种情况被排除的任意子阵，只要它有余量，以上论证仍然成立。对 $i\ge1$，在第 $n_i$ 列为每个 $j<i$ 取一个点 $x_i(j)\in Q(n_i)\cap H_j$，避开其余 $H_k$、$k<i$。把这些点作为新三角阵的第 $i$ 列。每个 $H_j$ 在充分晚的列恰占一个点，可以删除。其它成员对每个固定的 $j$ 只能在有限多列占据 $x_i(j)$，因为它们与 $H_j$ 交有限。宽度无界的集合仍由某一保留成员以无界宽度命中，理由是不同列用的是不同的原块。

把第 $i$ 列位置 $j$ 当成边 $\{j,i\}$。每个保留成员是一张局部有限图。相异的图只有有限条公共边。对任意 $D'\in[\omega]^\omega$，某一张图在 $D'$ 上的诱导子图有无界的向前邻居数，因为 $[D']^2$ 的列宽无界。若还要使每个保留成员自己的宽度趋于无穷，按[三角阵篇 §4](MAD_BLOCK_REDUCTION.md)用 $\mathfrak s$ 决定各门槛、删去有界者并补齐列长。上面的二择本身不使用 $\mathfrak s$。
