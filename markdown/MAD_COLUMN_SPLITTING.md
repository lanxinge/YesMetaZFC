# 用三角阵的分裂数提前结束块搜索

这篇讨论原稿问题 10.1，只给附加条件下的结论。它与[按截止点取表](MAD_DEADLINE.md)和[从反例抽取极大族](MAD_BLOCK_REDUCTION.md)是不同的两次归约。前一份限制排程，后一份限制抽取失败。本篇直接限制**块搜索必须走到多高**。

令
$$
 \Delta=\{(n,i):i<n<\omega\},\qquad
 J=\{A\subseteq\Delta:\sup_n|A(n)|<\omega\}.
$$
这是通常的 $\mathrm{ED}_{\rm fin}$，只差起点编号。按 [Filipów，第 1 页](https://mat.ug.edu.pl/~rfilipow/papers/splitting.pdf#page=1) 的商代数记法，$\mathfrak s(J)$ 是使每个 $J$ 外的集合都能被切成两个 $J$ 外集合的最小切集族大小。

**定理。** 假设
$$
 \mathfrak b=\aleph_1,\qquad
 \mathfrak s=\aleph_{\omega+1}\le\mathfrak a .
$$
若 $\mathfrak s(J)<\mathfrak s$，则 $P_{\mathfrak c}$ 成立。无需对 $\mathfrak c$ 另作限制，也不需要在 $\aleph_\omega$ 上假设方阵。

**一般形式。** 令 $\kappa=\mathfrak b<\mu=\mathfrak s\le\mathfrak a$。只要有基数 $\lambda$ 满足
$$
 \max\{\kappa,\mathfrak s(J)\}\le\lambda<\mu
$$
且在高度 $\lambda$ 能对序型 $\kappa$ 的标记集排原稿 7.1 的表，允许截止点等于 $\lambda$，则 $P_{\mathfrak c}$ 成立。特别有以下两个范围。

* $\kappa=\aleph_1$，$\mathfrak s(J)\le\aleph_\omega<\mu$。取 $\lambda=\aleph_\omega$，用 3.1(i) 的 $H_\omega(\rho)$。
* $\aleph_1<\kappa<\aleph_{\omega_1}$，$\mathfrak s(J)\le\aleph_{\omega_1}<\mu$。取 $\lambda=\aleph_{\omega_1}$，用 3.1(ii) 的 $H_{\omega_1}(\rho)$。

原稿 7.1 的归纳只问 $\kappa\le\rho<\lambda$ 的相遇族，极限高度 $\lambda$ 自己的相遇族没有用到。两行都允许 $\mu$ 为任意更大的奇异基数。

## 1　从一个三角阵取得同时适用的切集

记 $C=\langle C_i:i\in\omega\rangle$ 为任意两两不交的非空有限块，$J_C$ 为相应的有界块宽理想。存在一族 $\mathcal S\subseteq\mathcal P(\omega)$，大小至多
$$
 \max\{\mathfrak b,\mathfrak s(J)\},
$$
同时对每个 $C$ 和每个 $Y\subseteq\bigcup_i C_i$、$Y\notin J_C$，有 $S\in\mathcal S$ 使
$$
 Y\cap S\notin J_C,\qquad Y\setminus S\notin J_C . \tag{1}
$$
这里不带旧几乎不交族产生的理想。

取 $\mathfrak b$ 个无最终上界的严格递增函数 $q:\omega\to\omega$。对每个 $q$ 的区间 $I_j=[q(j),q(j+1))$，固定单射 $e_q$，把各 $I_j$ 分别送到 $\Delta$ 的**互异**列中，每列选得足够长。低于 $q(0)$ 的有限部分忽略。将一族最小的 $J$ 分裂族沿各个 $e_q$ 取逆像，这就是 $\mathcal S$。

给定 $C,Y$，在互异原块的 $Y$ 部分取有限包 $D_n$，使 $|D_n|=n+1$ 且 $\max D_n<\min D_{n+1}$。这是可行的，因为略去有限多个原块仍有无界宽度。取严格递增 $f$ 使每个 $[t,f(t))$ 包含一整包。某个 $q$ 有无限多个 $j$ 满足 $q(j+1)\ge f(q(j))$。否则每个 $q$ 最终都被 $j\mapsto f^j(j)$ 支配。确实若从 $j_0$ 起均失败，则 $j\ge\max(j_0,q(j_0))$ 时 $q(j)\le f^{j-j_0}(q(j_0))\le f^j(j)$。

在每个成功区间只取一整包，令 $Z$ 为这些包的并。$e_q[Z]$ 的列宽无界，故有一张表将它分成两个列宽无界的集合。每一张非空像列只涉及**一个**原块，故同一个逆像同时给出式 (1)。若改为取区间内全部点，这一步可能把来自许多窄原块的贡献错误相加。

**下界与两个次序的区别。** 实际上
$$
 \min\{\mathfrak b,\mathfrak s\}\le\mathfrak s(J)\le\mathfrak s .
 \tag{1.1}
$$
右边只需对宽度趋于无穷的无限列集作普通分裂，再取整列的并。证明左边，设切集族 $\mathcal F$ 大小小于左端。对每个 $S\in\mathcal F$ 和 $i<\omega$ 用列集 $\{n>i:i\in S(n)\}$，以 $\mathfrak s$ 同时取一个不被分裂的无限 $D$。记 $L_S$ 为在 $D$ 上最终入选的所有 $i$。再用 $\mathfrak s$ 取 $I=\{i_0<i_1<\cdots\}$ 不被任何 $L_S$ 分裂。

对 $j\ge1$，令 $g_S(j)$ 是一个大于 $i_{j-1}$ 的界，在 $D$ 中超过它时，前 $j$ 个行号 $i_0,\ldots,i_{j-1}$ 的判定都已和 $L_S$ 一致。用 $\mathfrak b$ 在 $D$ 中取严格递增的 $n_j>i_{j-1}$，使对每个 $S$ 最终 $n_j>g_S(j)$。只在第 $n_j$ 列放入这 $j$ 点。所得集合宽度无界，但对每个 $S$，充分晚的列上某一侧只含 $I$ 对 $L_S$ 的有限个例外，故该侧宽度有界。这样证明了左边。

反向在任一满足式 (1) 的族中，只取一个把 $\Delta$ 编为自然数的固定分块，就已经得到 $J$ 分裂族。结合上界构造，在 $\mathfrak b\le\mathfrak s$ 时，**同时对所有分块完成式 (1) 的最少切集数恰是 $\mathfrak s(J)$**。在 $\mathfrak s<\mathfrak b$ 时式 (1.1) 只给出固定三角阵的分裂数等于 $\mathfrak s$，取逆像时使用的区间族可能更大。该方向可改看[分裂计数篇](MAD_SLOW_SPLITTING.md)。

## 2　从只分裂 $J_C$ 正集到真的树分裂

用原稿 §5 的可调层和指定层，树高 $\mu=\mathfrak s$。按一般形式选择 $\lambda$，先在前 $\lambda$ 层放下列两组切集。

* §1 的 $\mathcal S$。由 $\lambda$ 的选择，其大小至多 $\lambda$。
* 原稿 7.1 的表与 4.4 的测试。取标记序型 $\kappa$，排程高度只到 $\lambda$，含右端点。每个无限表段配 $\kappa$ 个测试。

用不交的奇数余数放这两组。再在 $[\lambda,\mu)$ 放原稿 4.3 的正分裂族，保留可调层。所有切集在知道未来块序列以前已经规定。

固定一个状态，其旧片段族为 $E$。对任意块域 $Y\notin I(E)+J_C$，不可能有一条长 $\lambda$ 的历史使每个反侧 $W_t$ 都满足
$$
 Y\cap W_t\in I(E)+J_C\qquad(t<\lambda). \tag{2}
$$
确实，按原稿 7.2 的首次分歧论证，取在 $Y$ 上有正宽度且在此前缀第一次分歧的旧片段。若分歧位置至少有 $\kappa$ 个，前 $\kappa$ 个位置已有一张表无限命中，原稿 4.4 的测试会在前 $\lambda$ 层给出真正的正分裂，违反式 (2)。每个位置只贡献有限多个正片段。因此这些片段组成大小严格小于 $\mathfrak b$ 的族 $E_0$。式 (2) 中每个反侧都可取有限支撑于 $E_0$，因为一个在 $Y\cap W_t$ 上有正宽度的旧片段不可能沿选定一侧走过 $t$，也不可能以自己的私有终端提前结束而仍与历史相容。

由原稿 4.1 对恒定的 $Y$ 和 $E_0$ 取 $Q\subseteq Y$，$Q\notin J_C$，$Q\perp E_0$。于是每个 $Q\cap W_t$ 有界宽。由 $\lambda<\mathfrak s$ 和原稿 4.2，甚至可将这些交都变成有限。仅用有界宽已经矛盾，因为 §1 的某个切集会使 $Q$ 的两侧都有无界宽度，而它已在这段历史中出现。这说明不必预先要求式 (1) 中的分裂就对 $I(E)+J_C$ 成立。

## 3　同一棵树上的两种抽取

对块搜索，每次真实分裂后把域换成选中一侧。新域对以前已经走过的所有反侧仍满足式 (2)，在较早的真实分裂处交为空。若下一次分裂迟至 $\lambda$ 或以后，就对这个新域违反 §2。因此前 $\omega$ 次分裂各在 $\lambda$ 以前。它们的上确界**可以等于** $\lambda$，但仍严格小于 $\mu$。每个恒定段内同样只有少于 $\kappa$ 个首次分歧支撑，由 $\kappa=\mathfrak b$ 的不可数正则性，合计仍少于 $\mathfrak b$。按原稿 7.2 末段，用 4.1 处理递减的域，再用 4.2 处理全部反侧，即得兼容新标签的宽度无界集合，与所有旧片段有限交。

普通搜索可以走得更高。由原稿 4.3 保证继续分裂。因 $\operatorname{cf}\mu>\omega$，前 $\omega$ 次分裂的极限标签长度仍小于 $\mu$。这里不要求 $\mu$ 正则。每个非分裂处取其有限支撑，合并得 $E_0$，大小小于 $\mu\le\mathfrak a$。对可数列递减域用[三角阵篇 §2](MAD_BLOCK_REDUCTION.md)的非支配对角化和普通 $\mathfrak a$ 抽取。所得无限集几乎避开所有旧反侧，满足同一个树规则。这里只用 $\mathfrak s\le\mathfrak d$ 和 $\mathfrak s\le\mathfrak a$，没有在普通搜索中误用只有前 $\lambda$ 层才提供的排程。

所以原稿定理 5.1 两项均成立，得到 $P_{\mathfrak c}$。

## 4　反例要同时满足什么

固定 $\lambda$ 使 $\mathfrak b\le\lambda<\mathfrak s\le\mathfrak a$ 且相应排程存在。由一般形式和式 (1.1)，反例必须满足 $\lambda<\mathfrak s(J)\le\mathfrak s$。回到问题 10.1，若 $P$ 失败，$\mathfrak s=\aleph_{\omega+1}$ 又是该界的后继，故
$$
 \mathfrak s(J)=\mathfrak s=\aleph_{\omega+1},
 \qquad \mathfrak a(J)=\aleph_1 .
 \tag{3}
$$
第二式用[三角阵篇 §3](MAD_BLOCK_REDUCTION.md)的两两有限交见证，加上可数个正集不可能构成无限极大反链的对角化。这里 $\mathfrak a(J)$ 指商代数的最小无限极大反链大小，第一式中的分裂数取同一商代数。两者针对的是同一个固定理想。式 (3) 还没排除反例。特别不能把 [Raghavan–Steprāns 2.23](https://arxiv.org/pdf/2106.15650#page=6) 对无原子列商的乘积定理直接用在有限列上。
