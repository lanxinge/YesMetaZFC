# 只复用有限条引理，精确长出一条一致性进程

[本轮导读](Capacity.zh.md) · [跨轮切的定义](Cuts.zh.md) · [单轮反射定理](Reflection.zh.md)

这里把两种操作放进同一次计算。用[算术篇](Arithmetic.zh.md)的 $S$，固定有限 $q\ge2$，条件上限先取 $g=q$，正宽度不限。每一块只做一次合并。下一块只可带入上一块的有限条引理，秩限为 $c$，记所得理论为 $F_n$。定义

$$
P=S+\mathrm{True}\,\Pi^0_2,\qquad B=S+\mathrm{True}\,\Pi^0_q,\qquad
\Lambda_0=\top,\qquad
\Lambda_{i+1}=\Lambda_i\land\mathrm{Con}(B+\Lambda_i).
$$

所有一致性句都用[真公理有限表的证明谓词](Arithmetic.zh.md)表示。每个 $\Lambda_i$ 都取秩至多 $q+1$ 的固定写法。具体地，先将 $s,p$ 配成一个全称变量，公理 $\Lambda_i$ 只以一个数码出现在检验项内。有限合取不使秩增长。

## 1　有限表的精确值

若 $c\le q$，已知 $F_n=F_1$ 对一切 $n\ge1$ 成立。若 $c\ge q+1$，则

$$
\boxed{\quad F_n=\mathrm{Cn}(P+\Lambda_n)\quad(n\ge1).\quad}
\tag{1}
$$

每次传递一条合取句就达到了允许传递任意有限多条引理的效果。这里的传递从第一个完整块之后开始，第零轮仍只是 $S$ 的普通后果。

**证明。** 第一步由[单轮反射定理](Reflection.zh.md)得到 $F_1=\mathrm{Cn}(P+\mathrm{Con}(B))$。假设已算到 $n$。下界选取 $\Delta=\{\Lambda_n\}$，再用一次同一定理。这一轮的底层理论 $S+\Lambda_n$ 仍可有效枚举、标准可靠，给出所需一致性断言。

上界取任意有限表，合取为 $\delta\in F_n$。新的单轮结果是

$$
\mathrm{Cn}\big(P+\delta+\mathrm{Con}(B+\delta)\big).
$$

这里和下界均采用普通演绎定理对应的证书翻译，将有限扩张的公理写成证明检验中的前件。两种相互转换的程序在 PA 中可验证。

从 $P+\Lambda_n$ 到 $\delta$ 只用了有限个真的 $\Pi^0_2$ 句。这些句子既在 $P$ 中，也可放入 $B$ 的真表，因为 $q\ge2$。将这份固定推导编码，$P$ 自己已经证明 $\Box_{B+\Lambda_n}\delta$。所以 $P$ 证明

$$
\mathrm{Con}(B+\Lambda_n)\to\mathrm{Con}(B+\delta).
$$

给出后一系统的反证时，先接上 $\delta$ 的证明即可。于是该单轮结果包含在 $\mathrm{Cn}(P+\Lambda_{n+1})$ 中。这也处理了有限表有任意高秩的情形。证毕。

每一步都是严格的。$F_n$ 包含于可靠理论 $B+\Lambda_n$，后者由第二不完全性不能证明下一条一致性句。$q=0,1$ 时第一轮已达到[整个系统的稳定层](Arithmetic.zh.md)，故特地排除这两个值。

## 2　提高一层假设，越过所有有限表

记 $A_1(q,q+1)$ 为只跑一轮、但允许更深一层闭条件的理论。则

$$
F_1\subsetneq F_2\subsetneq\cdots\subsetneq F_\omega
\subsetneq A_1(q,q+1).
\tag{2}
$$

由[有条件一致性](Arithmetic.zh.md)，该单轮系统对每个 $i$ 已给出

$$
\Lambda_i\to\mathrm{Con}(B+\Lambda_i).
$$

从恒真开始，每个固定 $n$ 用普通有限推理得到 $\Lambda_n$。它也包含 $P$，故包含 $F_\omega$。

构造一条真闭句 $\xi$，断言对所有 $i$ 都有 $\mathrm{Con}(B+\Lambda_i)$。这是秩至多 $q+1$ 的一句话。$i\mapsto\ulcorner\Lambda_i\urcorner$ 用固定模板拼接和数码插入作原始递归。把 $i$ 和一致性检验中的全称数码合并，仍只多出最外一层全称。每个固定的标准 $i$，PA 可以计算对应代码。因逐个有限扩张都标准可靠，$\xi$ 真，$B+\xi$ 包含所有 $F_n$。

单轮系统证明

$$
\xi\to\mathrm{Con}(B+\xi).
$$

若 $F_\omega$ 能证明它，$B+\xi$ 就证明自身一致性，矛盾。这条分离用的是**条件句**。没有在单轮内从逐项得到每个 $\Lambda_i$ 推出整体 $\xi$。

## 3　每次传递整批引理时，也有闭式

令 $A_n(q,q)$ 接收前一轮的全部结论。对所有有限 $n$，有

$$
\boxed{\quad A_n(q,q)=\mathrm{Cn}\big(S_{\min(2n,q+1)}+\Lambda_n\big).\quad}
\tag{3}
$$

该式也适用于 $q=0,1$，约定 $q=0$ 时 $B=S$。它把每轮的新增力量分成了提高两层的真句部分和前进一次的一致性部分。后者可被前者吸收。

**下界。** 真句部分已由[算术轮数定理](Arithmetic.zh.md)证明。若已取得 $\Lambda_n$，在可枚举的 $S+\Lambda_n$ 之上合并一次，得到 $\mathrm{Con}(B+\Lambda_n)$。由单调性和普通有限推理，取得 $\Lambda_{n+1}$。

**上界。** 若 $2n+2\ge q+1$，稳定上界 $S_{q+1}$ 已足够，$\Lambda_{n+1}$ 是秩至多 $q+1$ 的真 $\Pi^0_{q+1}$ 句。否则设 $2n+2\le q$。对第 $n+1$ 轮，条件秩至多 $q$，可直接吸收到矩阵 $\psi(x)$ 中。由归纳假设，所有数码实例可由 $S_{2n}+\Lambda_n$ 证明，于是

$$
\forall x\,\Box_{S_{2n}+\Lambda_n}\psi(\dot x)
$$

是真 $\Pi^0_{2n+2}$ 句。$n=0$ 时用普通证明谓词。对正 $n$，其复杂度来自[真公理表](Arithmetic.zh.md)中的一个存在块及 $\Pi^0_{2n}$ 检验。此句已在右侧理论中。每张 $2n$ 层真表都能转为 $q$ 层真表，在 PA 内把固定的 $H_{2n}$ 公式译成 $U_q$ 的一项并附上证明翻译即可。因此右侧理论推出 $\forall x\,\Box_{B+\Lambda_n}\psi(\dot x)$。

若某个 $x$ 使矩阵为假，[逐式的带参数完备性](Reflection.zh.md) 给出 $\Box_{B+\Lambda_n}\neg\psi(\dot x)$，与 $\Lambda_{n+1}$ 中的一致性断言冲突。故新结论已在右侧。归纳完成。

该论证每次在外部使用已知的定理集等式，重新选择下一轮的前提展示。未把两个仅知外延相同的证明谓词在算术内部直接等同。

## 4　两轮整批复用与任意多次有限复用谁强

仍取 $q\ge2$，$c\ge q+1$。将 (1) 和 (3) 放在一起，得到完整比较。$n,m$ 为正整数或 $\omega$，$s(q)=\lceil(q+1)/2\rceil$。

$$\begin{aligned}
F_m\subseteq A_n(q,q)
&\quad\Longleftrightarrow\quad n\ge m\ \lor\ n\ge s(q),\\
A_n(q,q)\subseteq F_m
&\quad\Longleftrightarrow\quad n=1 .
\end{aligned}$$

第一行充分性由公式立即得出。若 $n<m$ 且 $n<s(q)$，则 $2n\le q$。由 (3)，$A_n(q,q)$ 包含于 $B+\Lambda_n$，所以不能证明 $F_{n+1}$ 的下一条一致性句。第二行用算术层级。$F_\omega$ 是 $S$ 加真 $\Pi^0_2$ 和一个有效枚举的句列后的普通闭包，定理集合为 $\Sigma^0_3$。$A_2(q,q)$ 已含所有真 $\Pi^0_3$ 句，故不可能包含在 $F_\omega$ 中。

| 系统 | $q=2,3$ | $q\ge4$ |
|---|---|---|
| $A_2(q,q)$ 与 $F_\omega$ | 前者严格更强 | 不可比较 |
| $A_2(q,q)$ 与 $A_1(q,q+1)$ | 前者严格更强 | 不可比较 |

第二行也可以直接查[一般算术比较式](Arithmetic.zh.md)。当 $q\ge4$ 时，一边已经得到真 $\Pi^0_3$ 的全体，另一边已包含 $\Lambda_3$，分别超出对方。

这说明有必要同时记录跨块共用的引理数、条件秩与块数。这些计算都依赖指定的算术闭包。关于有限一致性进程、限制反射和保守性的经典背景，参见 [Beklemishev](https://www.phil.uu.nl/ozsl/articles/beklemishev03.pdf)。
