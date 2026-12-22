# 在壳临界点处搬运第一只投射模型

这是[堆栈传输](MS_STACK_MAP.md)所用的局部计算。对照 [JS 4.22 的证明](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=14)。其中直接写出第一只投射模型的超幂。这里说明何时可以用这个等式，特别是两种第三型的区别。

## 1　原图与有限支撑

设 $i:W\to R$ 完全初等，两边是相同正则高度 $\Omega$ 上基数无界的模型。取 $\alpha$ 为两边的极限基数，$i[\alpha]\subseteq\alpha$。设 $A=W\parallel\lambda$ 是 $W$ 中的一段，满足带序列的 $\mathrm{ZFC}^-$，最大基数 $\alpha$ 内部正则，$W\parallel\alpha$ 在其中。定义
$$
 U=\operatorname{Ult}(A,E_i\upharpoonright\alpha),\qquad
 k:U\to i(A),\quad k([a,f])=i(f)(a).
$$
代表取有限支撑 $a\subset\alpha$，函数域为 $[\xi]^m$，$\xi<\alpha$，要求 $a\subset i(\xi)$。$\xi$ 总可增大。$U$ 良基，$k$ 完全初等。$U$ 中 $\alpha$ 的源像仍为 $\alpha$，因为每个取值小于 $\alpha$ 的代表在 $A$ 内有界，其像被某个 $i(\xi)<\alpha$ 界住。各点用单坐标投影表示，故 $k$ 固定 $\alpha$ 以下且 $k(\alpha)=i(\alpha)$。

设 $\lambda<(\alpha^+)^W$，$P\triangleleft W$ 是高度至少 $\lambda$ 的第一只投射到 $\alpha$ 的实际段。于是 $A=P\parallel(\alpha^+)^P$，允许后继等于高度。这个认定见[堆栈起点 §4](MS_STACK_BASE.md)。对 $\lambda$ 处恰有顶行的情形，$A$ 取其被动载体。

欲证明在 $R$ 中 $U$ 上的第一只相应模型为从 $P$ 取出的 $Q$。以下有一条需要另查的连续性条件。若 $P$ 活动、$\rho_1(P)\le\alpha$、$c=\operatorname{crit}F^P<\alpha$，要求 $i$ 在 $b=(c^+)^P$ 连续。[传输篇 §2](MS_STACK_MAP.md)在具体图上证明它。

## 2　通常次数与因子图

先设 $\rho_{n+1}(P)=\alpha<\rho_n(P)$。用同样的支撑取 $n$ 次超幂，记
$$
 q:P\to Q,\qquad h:Q\to i(P),\qquad
 h([a,f])=i(f)(a).
 \tag{1}
$$
第零次取成员函数，正次数允许带参数的 $r\Sigma_n$ 项，后者在右端只搬项参数。低测试是 $\alpha$ 以下有界有限幂的子集，在 $W\parallel\alpha$ 内。外图 $i$ 在 $P$ 和它的集合满足关系上有定义，故点态测试给出保原子式及良基性。第三型在压扁域计算，活动小层的移位送到良基的目标超幂，见[第三型移位篇 §2](MS_TYPE3_SHIFT.md)。

这里用 [MSS 2.5.1](https://arxiv.org/pdf/math/9702207#page=20) 的次数超幂计算，说明与该处写法的关系。取低域图为 $i\upharpoonright A$ 的上述因子分解中 $A\to U$ 一段，它把 $\alpha$ 送到 $\alpha$。即使原文在 $[\alpha]^m$ 上写函数，支撑总已包含在某个 $i(\xi)$ 中，故可先截到 $\xi<\alpha$。每张 $\alpha$ 子集表都在 $A$ 中，判据与式 (1) 同。若 $\lambda$ 为高度，表仍在此共同被动层，不用把 $\lambda$ 当作常数。原文对第一、二型第零次的额外连续性要求由 §1 保证，因为 $b<\alpha$，下一低图在该处与 $i$ 相同。给定次数的真值与投射由[次数超幂](MS_DEGREE_ULTRAPOWER.md)给出。这里仍使用活动超幂为前鼠及高参数保持的精细结构结论。得到 $q$ 是 $n$-嵌入、$Q$ 对 $\alpha$ 健全，且 $q(\alpha)=\alpha$。最后一式在正次数也可直接核对，取值于 $\alpha$ 的项的图是 $\alpha$ 上可编码的 $r\Sigma_n$ 关系，由 $\alpha<\rho_n(P)$ 属于 $P$，因而在 $A$ 中。

**低段恰为 $U$。** 将[导出长商引理 2.1](MS_DERIVED_LOW.md)应用于 $A$。其中证明只需 $A$ 有集合上的坍塌与替代，每个元素在 $A$ 中有 $\alpha$ 上的带根关系码，且 $P$ 的 $\alpha$ 子集全在 $A$ 中。前两项由 $\mathrm{ZFC}^-$ 及最大基数 $\alpha$ 给出，后一项由 $A$ 的位置给出。于是每个代表取值于 $A$ 的部分有属于 $A$ 的实际函数图。反过来 $A$ 的每个成员代表也允许用于 $Q$，两边都将支撑截到某个 $i(\xi)$ 以下。因而
$$
 Q\parallel(\alpha^+)^Q=U,\qquad h\upharpoonright U=k .
 \tag{2}
$$
在 $n=0$、第三型、$\nu(P)=\lambda$ 时，压扁后的整个被动域就是 $A$，式 (2) 在压扁域取高度，向上再按顶行还原。

**$h$ 满足凝聚要求。** 第零次只须有界初等。正次数还要保持 $T_n$ 真例，见 [Schlutzenberg 2.1–2.2](https://arxiv.org/pdf/1506.04116#page=8)。对 $Q$ 的一个真例 $(\zeta,z,t)$，取 $\xi<\rho_n(P)$ 使 $q(\xi)>\zeta$，且 $z$ 有以 $q(\xi)$ 以下实参和若干像参数的 $n$ 级名字。第一点用 $q$ 在 $\rho_n$ 上共尾，第二点由式 (1) 的代表及 $a\subset\alpha$。取含所用参数的 $T=\operatorname{Th}_{r\Sigma_n}^P(\xi\cup\{p\})$。由 $q$ 的次数嵌入性，$q(T)$ 是完整的对应理论。$t$ 由这张理论对上述名字代入并限制到 $\zeta$ 以下得到。这个有限语法变换与表的截取是有界运算。因 $h q(T)=i(T)$ 为目标完整理论，$h(t)$ 是关于 $h(\zeta),h(z)$ 的真实理论。没有从仅有的逐点真值保持推出整张理论保持。

若 $h$ 非恒等，则其临界点至少为 $\alpha$。对 $h$ 使用 [Schlutzenberg 1.1](https://arxiv.org/pdf/2011.10037#page=7)，因 $\alpha$ 为目标基数，不会落在一次超幂的例外。未落入目标时只能是其 $\alpha$-核心，且 $i(\alpha)=\alpha$。这时 $i(P)$ 本身健全，故为恒等情形。于是 $Q\unlhd i(P)\triangleleft R$。由式 (2) 及 $\rho_{n+1}(Q)\le\alpha$，$Q$ 正是 $R$ 在 $U$ 上的第一只投射段。若有更早一只，它的下一层已坍缩 $U$ 的高度。若 $P$ 以活动顶行恰好盖住 $A$，$Q$ 同样盖住 $U$。

## 3　压扁高度恰为 $\alpha$

若 $\rho_0(P)=\alpha$，则 $P=(A,F)$ 且 $\nu(F)=\alpha$。取 $G=i(F)$ 在 $\alpha$ 的限制的平凡补全。$\alpha$ 是 $i(F)$ 的生成元的极限，因为每个原生成元的像仍是生成元且这些像在 $\alpha$ 共尾。若 $i(\alpha)=\alpha$ 就用 $i(F)$，否则按初段条件，$G$ 在 $R$ 的序列上，$\alpha$ 是基数排除备选项。

对 $\xi<b$，按[压扁边界篇 §1](MS_STACK_TOP.md) 在 $A$ 取 $T_\xi=F\cap([\alpha]^{<\omega}\times J_\xi)$。$k$ 的像含 $i(T_\xi)$。因 $i$ 在 $b$ 连续且 $i(b)<\alpha$，截取后即含 $i(F)$ 的全部相应片。$k$ 固定 $\alpha$ 以下各点，所以各片的逆像就是 $G$ 的相应片。[同篇 §2](MS_STACK_TOP.md)的两个子集包含给出 $G$ 的行号为 $\operatorname{ht}U$，故 $Q=(U,G)$ 是实际的第一只投射段。这个分支没有调用不存在的 $n$。

## 4　在反射壳中双向恢复

只给 $i\upharpoonright(W\parallel\alpha)$ 和两只模型中的一只，另一只的恢复方式如下。

* 从 $P$ 求 $Q$ 时，对 §2 只计算低测试表及其像，按式 (1) 取商。§3 中只需将每张片限制到低于某一 $\xi<\alpha$ 的支撑再送出，取遍这些支撑和 $\xi<b$ 的测试界。因两处像都共尾，这确定 $G$。
* 从 $Q$ 求 $P$ 时，§2 由次数嵌入及参数保持有
$$
 \operatorname{ran}q=\operatorname{Hull}_{n+1}^{Q}
       (i[\alpha]\cup\{\vec p_{n+1}^Q\}).
$$
右端的传递坍塌给 $P$，第三型按压扁语言先坍塌再恢复。§3 则对任一低测试 $X$ 和支撑 $a\subset\alpha$，以 $i(X)\in G_{i[a]}$ 判断 $X\in F_a$。临界点 $c$ 和 $b$ 可以是反射壳中已逐点固定的低序数。由 $A$ 和这个谓词恢复 $P$。

两种计算都只需要给定集合的满足关系、有限语法和良基坍塌，不需要把原来高度为 $\Omega$ 的整张 $i$ 放进小壳。
