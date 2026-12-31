# 哪些理想能被可数个上多孔集覆盖

[标准模型专题](README.md) · [英文短稿](../../../output/pdf/UpperPorosity.pdf) · [排版源](UpperPorosity.tex) · [PorousFusion](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousFusion.lean) · [PorousReorder](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousReorder.lean)

本文给出对 Klinga、Nowik、Wąsik [问题 4.5](https://arxiv.org/pdf/2512.07711#page=10) 的回答。用的是论文定义 4.3 的二进制前缀形式。没有对文献优先权作判断。

## 一次重排的判据

把 $X\subseteq\omega$ 看作二进制列。若在 $X$ 的前 $n$ 位后可以再接 $k$ 位，使得到的柱集和 $C$ 不相交，就说该处有长 $k$ 的孔。允许更短的孔等价，因为可以补长。以下三种要求把统一性放在不同地方。

| 要求 | 量词 | 对向下闭族 $\mathcal H$ 的可数覆盖判据 |
|---|---|---|
| 每片都有全程固定长度 $k\ge1$ 的孔，记作 $SP_k$ | 每个前缀都有长 $k$ 的孔 | 每个成员只有有限多个起点能连取 $k$ 个 1 |
| 每片各有孔长和起始界，记作 $SP$ | 所有充分长的前缀都有相应的孔 | 每个成员都没有任意长的连续 1 段 |
| 每片上多孔，记作 $\sigma UP$ | 每点各有一个孔长，在该点沿途无穷多次出现 | **存在一个置换 $f$，使所有 $f^{-1}[X]$ 都没有任意长的连续 1 段** |

第二行在理想上的判定来自[原文定理 3.3、3.6](https://arxiv.org/pdf/2512.07711#page=8)。这里也对向下闭族重证了。第三行的置换在所有 $X$ 之前选，置换后的连续段上界允许依赖于 $X$。任意给定的置换并不保孔长。这个定理解释了为什么可数上多孔覆盖在向下闭族上却对置换不变。

**有限集合形式。** 第三行等价于存在一张可数表 $D_{i,n}\subseteq[n,\infty)$，使每行的大小有界，即 $\sup_n |D_{i,n}|<\infty$，并且

$$
   \forall X\in\mathcal H\ \exists i\ \forall^\infty n\quad D_{i,n}\nsubseteq X.
$$

表中元素的直径可以无界，例如 $\{n,2^n\}$。这里要求最终不完整包含，单有无穷多次遗漏还不够。

## 从表到孔，再从没有表到一个反例

把每项升序排列。$P_k(X,n)$ 表示这一行第 $n$ 项的前 $k$ 个元素都在 $X$ 里，不足 $k$ 个就取全部。若一行最终总有遗漏，存在最大的 $k$ 仍使 $P_k$ 无穷多次成立。固定行号、$k$ 和 $P_{k+1}$ 开始永不成立的界。每次 $P_k$ 成功，在第 $k+1$ 个元素的位置写入 1，所得柱集就与这一片不交。该位置不小于 $n$，所以孔可在任意靠后处出现。这样甚至能统一取孔长 1。

反过来，假设没有任何表能做到。给定任意一列上多孔集 $C_i$。我们构造 $X\in\mathcal H$ 同时避开所有 $C_i$。

1. 对每个有限集 $s$、编号 $i$ 和整数 $r$，考察是否对任意 $a$，都存在 $D\subseteq[a,\infty)$，$|D|\le r$，使 $s\cup D\notin\overline{C_i}$。这里有限集视为后续全零的无限点。若成立，在同一行对 $a=n$ 各选一个 $D$。若不成立，则在某个界之后**每个**这样小的添加都仍在闭包中。
2. 三元组可数。由反假设得到 $A\in\mathcal H$，每行都有无穷多项完整落在 $A$ 内。此后任一肯定三元组在任意靠后处，都能用 $A$ 中的点逃出闭包。
3. 第 $k$ 步已有 $s_k\subseteq A\cap[0,b_k)$。只考虑与当前柱集相交的 $C_i$。在 $i\le k$ 中选最小的可逃编号 $j$ 和相应的 $r$。若没有则令 $j=k+1,r=0$，本步不添加。所有当前尚可能且 $i<j$ 的三元组 $(s_k,i,r+k)$ 都是否定的。取共同界 $a_k>b_k$，在它之后添加至多 $r+k$ 个点都不能逃出这些闭包。
4. 从 $a_k$ 以后选至多 $r$ 个点完成本次逃离，得到 $s_{k+1}$。选 $b_{k+1}\ge a_k$ 盖住其支撑并见证与所选 $C_j$ 分离。对任何 $n\ge a_k$，从 $s_{k+1}$ 截取前 $n$ 位，再任填 $k$ 位并以零延长，所得点在 $s_k$ 上只加了至多 $r+k$ 个点。因此所有受保护的 $C_i$ 都与这个柱集相交。
5. $X=\bigcup_k s_k\subseteq A$，在这里使用向下闭性。若 $X\in C_i$，则该编号一直可能，每个真正选出的编号一去不返，故最终总有 $j>i$。当 $a_k\le n<a_{k+1}$ 时，$X$ 的前 $n$ 位正是第 4 步检查的前缀。每个固定孔长最终都不可能再出现，矛盾。

这个论证不能只检查最后一次加点的位置，两个修改之间的间隙也必须检查。共用的 $A$ 则解决另一个困难，理想不必对可数并封闭。

## 从表到置换

按自然数枚举所有 $(i,m)$。第 $m$ 次给第 $i$ 行抽取原下标至少为 $m$ 的一项，放在所有先前支撑以后，并且留一个新空位。这样跨行也不相交，未用的整数仍有无穷多个。取正整数行宽 $w_i$。把选出的第 $(i,m)$ 项放入新序列的位置

$$
2^{i+1}(2j+1),\qquad w_i(m+1)\le j<w_i(m+2).
$$

每组最多 $w_i$ 个元素，位置够用。所有奇数位空闲，按秩配对双方的剩余位置即可补成双射。固定一行的组距有界，所以这一行从某处起每组都有遗漏，等价地给出了该成员在新顺序中的一个连续段上界。

反向甚至只需 $f$ 有有限纤维。取 $u_n$ 使 $t\ge u_n$ 时 $f(t)\ge n$，再取 $D_{i,n}=f[[u_n,u_n+i)]$。缺少某种长度的整段就保证相应一行的每项都不能完整包含。这同时给出沿 Katětov–Blass 归约向下封闭的性质。

## 固定孔长与理想的例子

若某个 $X$ 有无穷多个 $k$ 连段，依次延长一个支撑在 $X$ 中的点，在下一个完整 $k$ 连段中填入要避开的覆盖片的孔。反过来，按最后一个 $k$ 连段之后的界及该界以前的精确前缀分片。在界以前一步便可违背指定前缀，在界以后连填 $k$ 个 1 即可。若允许不同覆盖片有不同孔长，则用任意长连段和任意晚的起点重复前一论证即可。

- 对理想，允许先重排后再要求某个统一孔长，恰好等价于不稠密（非 tall）。非稠密时，把与理想每个成员都只有有限交的无限集抽成无限子列，放在偶数位，孔长 2 便够。稠密时，任取无穷多两两不交的 $k$ 连段，按第一个位置、第二个位置依次用稠密性抽无限子列，最后有限并给出包含无穷多个完整段的成员。
- 对 $P$ 理想，$\sigma UP$ 也等价于非稠密。稠密时每行独立用前一有限论证得到一个成员包含该行无穷多项，再以模有限上界把各行合并。反例是普通密度零理想，它稠密并且是 $P$ 理想，故没有这种可数覆盖。具体地，稠密性可由指数抽稀得到，模有限上界可在第 $m$ 段接入前 $m$ 个集合，切点取到前 $m$ 个集合的并在此后前缀密度始终低于 $1/m$。
- 对正权重可和理想 $\{X:\sum_{n\in X} a_n<\infty\}$，假设总和发散。它是 $P$ 理想，因为可从第 $m$ 个集合去掉有限前段使余下权重小于 $2^{-m}$，再取并。它稠密当且仅当 $a_n\to0$。因此它为 $\sigma UP$ 当且仅当 $a_n$ 不趋于零。
- 若整张表的所有行共用一个有限上界，表判据的否定退化为普通的 [$\omega$-hitting](https://arxiv.org/pdf/1501.02400#page=3)。对每个给定的可数无限集族，一个成员和每个集合的交都无穷。逐坐标做有限次并即可。每行上界各自有限的条件严格更强，取所有非分段有界隙集构成的 [Brown 理想](https://arxiv.org/pdf/2512.07711#page=3)。它包含间隔趋于无穷的集合，可以轮流抽稀命中任一可数族，却不含厚集，所以已是 $\sigma$-多孔。

## 核验位置

[UpperPorosity](../../../YesMetaZFC/Model/SetTheory/Supertasks/UpperPorosity.lean) 给出定义，[PorousRows](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousRows.lean) 给出一步孔，[PorousResponses](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousResponses.lean)、[PorousStep](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousStep.lean)、[PorousFusion](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousFusion.lean) 处理共同支撑、逐步保护与无限拼接。[PorousMatching](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousMatching.lean)、[PorousPlacement](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousPlacement.lean)、[PorousReorder](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousReorder.lean) 完成等距放置和双射扩张。[PorousIdeals](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousIdeals.lean)、[PorousLower](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousLower.lean)、[PorousTall](../../../YesMetaZFC/Model/SetTheory/Supertasks/PorousTall.lean) 给出理想推论及固定孔长分类。主定理 `criterion_l`、`permutation_l`、`reorder_lower_l`、`common_length_l` 和 `p_ideal_l` 是普通宿主自然数上的证明。上述三个具体理想的应用属于纸面推论。
