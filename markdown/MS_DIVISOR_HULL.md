# 用低截面和一次对角化认出除子的小段

这是 [Schimmerling–Zeman，简称 SZ，2.1–3](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=26) 在本题中的另一份候选推导。要点是**在标准参数壳里取回每个低集合的截面**。这样检验小段的健全性时，不必再将它的核心作一次星号商，然后比较两只大商。以下仍用 Zeman 的参数普遍性及普通凝聚。文末给出只用低子集的强性判据。

## 1　先有壳，后有小段

在[局部方阵篇](MS_LOCAL_SQUARE.md)的 $W$ 内取 $N=N_\tau$，令 $r_j(X)=\omega\rho^j_X$，$r_{n+1}(N)=\kappa<r_n(N)$，$p=p_N$。记
$$
 H_X(\xi,t)=\operatorname{Hull}_{\Sigma^{(n)}_1}^X(\xi\cup\{t\}).
$$
壳用统一的有限元 Skolem 求值。固定 $p$ 的一个低端部分 $q$，置 $r=p\setminus q$。以下假定 $(\delta,q)$ 满足除子定义，即 $\delta\le\kappa$，$H_N(\delta,r)$ 在第 $n$ 型共尾，且
$$
 \lambda=\min\big((H_N(\delta,r)\cap\operatorname{Ord})\setminus\delta\big),
 \qquad \kappa<\lambda<r_n(N),\qquad q=p\cap\lambda .
$$
写 $a:A\simeq H_N(\delta,r)$，$\bar r=a^{-1}(r)$，故 $a(\delta)=\lambda$。此时还不知 $A$ 是真正的初段。

先说明 [SZ 第 26 页式 (1)–(3)](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=26) 在这里的输入。壳图保持第 $n$ 型一级公式，$\delta$ 是临界点，故在 $A$ 中为正则基数。$\lambda$ 是 $N$ 中大于 $\kappa$ 的基数，故至少为 $\tau$。若等于 $\tau$，在 $J_\lambda$ 中读最大基数就会把 $\kappa$ 放入壳，违反最小性。对任一 $\alpha<\delta$，在 $J_\lambda$ 中有高于 $\alpha$ 的基数，反射到 $J_\delta$ 可见 $\delta$ 是极限基数。这里 $J_\tau\prec J_{\kappa^+}$，$\kappa$ 为 $W$ 中极限基数，故这些低基数在 $W$ 中也是真的。两边在 $J_\delta$ 上相同，且它已包含 $W$ 中每个严格小于 $\delta$ 的序数的全部子集。

由 [SZ 1.4](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=20)，$A$ 是同型普通前鼠。本题只需被动或 A 型。壳的生成性给出
$$
 A=H_A(\delta,\bar r),\qquad
 r_\omega(A)=r_{n+1}(A)=\delta<r_n(A).
 \tag{1}
$$
上界可直接对这个壳的枚举作 §3 的对角化，下界用 $J_\delta$ 的低子集正确性。固定次数的壳坍塌使 $\delta$ 属于第 $n$ 型。由式 (1) 的生成性，$\bar r$ 是该级的生成参数，$p_A\le^*\bar r$。这里用 Zeman 9.2.15 后的标准参数分层式，最终投射在这一级已经达到。由[局部方阵篇 §2](MS_LOCAL_SQUARE.md)的普通凝聚对 $a$ 的第一结论，$A$ 弱可迭代。其真段沿 $a$ 相对化到真实真段，故也都具有坚实性。这足以用 Zeman《Inner Models and Large Cardinals》9.2.14–15，尚未用凝聚定理中要求源在临界点以上健全的第二结论。

## 2　先把所有 $\lambda$ 子集表示为小关系的截面

取任意 $X\in N$，$X\subseteq\lambda$。因为 $N=H_N(\kappa,p)$，$q\subseteq\lambda$，有一个单值的第 $n$ 型一级求值，使
$$
 X=h_N(v,r),\qquad v\in\lambda^{<\omega}.
$$
用 $\lambda$ 上的固定配对可将 $v$ 写成一个输入，取相应的一元程序。令 $D(z,Y,v,r)$ 是该求值的有界核，存在量 $z$ 在第 $n$ 型。由共尾性，取 $u\in H_A^n$ 使 $a(u)$ 同时容纳成功证书及 $X$。后者属于第 $n$ 型，因为 $\lambda<r_n(N)$ 且 $N$ 可接受。取一份足够高的传递层作共同界即可。

在 $A$ 中作表
$$
 R=\{(t,i)\in\delta^2:
       \exists z,Y\in u\ (D(z,Y,t,\bar r)\land i\in Y)\}.
$$
核对只用第 $n$ 型有界公式，$\delta<r_n(A)$，故 $R\in A$。当 $n=0$ 时直接用有界分离。将表的定义等式经 $a$ 送出，对 $v$ 代入，单值性给出
$$
 X=\{i<\lambda:(v,i)\in a(R)\}.
 \tag{2}
$$
这里 $v$ 不必在 $a$ 的像中。把同一次计算中的 $i\in Y$ 换成 $i=Y$，就得到序数输出的相应小函数。对非法输入补零。此处的 $R$ 允许依赖给定的 $X$，不要求把全部关系一次收进 $A$。

取标准参数壳 $L=H_A(\delta,p_A)$。由 Zeman 9.2.15 引用的 5.1.7(c)，$L$ 的坍塌与 $A$ 拥有相同的 $\delta$ 子集。故有 $S\in L$ 使
$$
 S\cap\delta^2=R .
$$
具体地，用 $\delta$ 上的固定配对编码 $R$，在坍塌中取这份码，再沿逆坍塌送回。低坐标逐点固定，回来的关系可能多出高坐标。由 $a$ 保持上面的截面等式，
$$
 a(S)\cap\lambda^2=a(R),\qquad
 a(S)\in H_N(\lambda,a(p_A)).
$$
在该壳内用 $v$ 对 $a(S)$ 取截面，得 $Y$。于是
$$
 \forall X\in N\cap\mathcal P(\lambda)\quad
 \exists Y\in H_N(\lambda,a(p_A))\qquad X=Y\cap\lambda .
 \tag{3}
$$
取 $Y$ 时没有用 $\lambda$ 作参数，只对一个已有关系作定点截面。即使 $\lambda$ 本身不在这个壳中，结论也成立。

## 3　真正迫使参数相同的对角集

置 $t=a(p_A)$。若 $p_A<^*\bar r$，则 $t<^*r$。令 $\gamma=\max(t\mathbin{\triangle}r)$，于是 $\gamma\in r$，$\gamma\ge\lambda$，且
$$
 t\setminus\gamma=p\setminus(\gamma+1).
$$
特别地，$t$ 除去两边公共的高端部分后只剩 $\gamma$ 以下的有限参数。

**先排除 $\gamma\ge r_n(N)$。** 当 $n=0$ 没有这一步。对 $m<n$，若坐标 $\bar\alpha\in\bar r$ 落在 $[r_{m+1}(A),r_m(A))$，其像 $\alpha$ 落在 $[r_{m+1}(N),r_m(N))$。这是因为各型域的成员资格沿 $a$ 双向保持。要认出高端部分，只须将对应的广义坚实性见证拉回，见 [SZ 第 8–10 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=8)。

具体地，$r$ 在 $N$ 中为 $n$ 级非常好参数，因为 $p$ 是且去掉的 $q$ 全在 $r_n(N)$ 以下。$\bar r$ 在 $A$ 中也有这个性质。给 $y\in A$，对 $a(y)$ 取第 $n$ 个域中的有限输入，用参数 $r$ 作第 $n$ 级求值产生它。这个存在断言按第 $n$ 型一级保真反射，故 $y$ 也这样产生。于是 $a$ 在以这两个非常好参数所作的第 $m$ 个约化上保持 $\Sigma_{1+n-m}$，至少保持 $\Sigma_2$。

在 $N$ 中取 $\alpha$ 处的标准坚实性见证 $(Q,w)$。它连同所用的有限多个型域、参数和关系码都在 $H_N^m$ 中。事实上 $Q$ 由 $\alpha$ 以下有限元组和见证参数生成，$Q\in N$，在 $N$ 中对这个集合结构相对化统一求值即可枚举它，其遗传大小至多 $|\alpha|^N<r_m(N)$。若 $H_N^m$ 为整域，直接使用。现在在第 $m$ 个约化中断言存在一份广义见证。对每个低输入，原结构在 $\alpha$ 的严格上方参数下若有一次第 $m$ 型一级成功，见证结构在 $w$ 下也有相应成功。前件译为约化上的一级式，后件在已给集合上有界检验，故整条断言为 $\Sigma_2$。高参数由 $r$ 取其固定长度的高端部分，按 Zeman 1.6.4 在约化中读出。因为 $\alpha\in r$，严格高于 $\alpha$ 的部分没有用到 $q$。

把这个存在断言反射，得 $\bar\alpha$ 处的广义见证。对所有 $m<n$ 这样做。由广义见证的标准参数判据及 Zeman 1.9.2，$\bar r\setminus r_n(A)=p_{A,n}$。故 $t$ 和 $r$ 在 $r_n(N)$ 及以上相同。这里只在较低型反射存在见证。最高的第 $n$ 型一般只有一级保真，不能照搬。

在 $N$ 上考察
$$
 Z=\{i<\lambda:\exists y\ (h_N(i,t)=y\ \land\ i\notin y)\}.
 \tag{4}
$$
这里 $h_N$ 为统一的第 $n+1$ 级枚举，输入含公式号和有限低元组的配对。式 (4) 按 Zeman 1.8.11 把好函数代入有界原子式 $i\notin y$。只计有定义的输入，故仍为第 $n$ 型一级定义。这里的 $\exists y$ 表示该次成功求值，无须另加一个遍历整个零型的无界量词。现在 $\kappa<\lambda\le\gamma<r_n(N)$。在 $N$ 中用 $\gamma$ 处的标准坚实性见证。它给出以 $p\setminus(\gamma+1)$ 及 $\gamma$ 以下有限序数为参数的第 $n$ 型一级真值。式 (4) 只需其固定的一项，故 $Z\in N$。

现在由式 (3)，在 $H_N(\lambda,t)$ 中有 $Y$ 使 $Y\cap\lambda=Z$。以某个 $i<\lambda$ 算出 $h_N(i,t)=Y$。则
$$
 i\in Z \iff i\notin Y\iff i\notin Z ,
$$
矛盾。于是 $p_A=\bar r$。由式 (1) 得 $A$ 健全。

## 4　实际初段和原鼠的输入段

现在对 $a$ 使用 Zeman 9.3.2 的第二结论。目标健全，非恒等图排除核心情形。$\delta$ 是 $W$ 中极限基数，不能在某个更小的真实段中有基数前驱。且 $E_\delta=\varnothing$，否则下一层已把真实基数 $\delta$ 坍缩。故
$$
 A\triangleleft N .
$$
写 $\vartheta=(\delta^+)^A$，没有后继时取段高。$J_\vartheta\subseteq A$ 中的 $\delta$ 子集已穷尽 $A$ 的全部 $\delta$ 子集。因为 $A$ 真实、健全且投射到 $\delta$，在其下一层出现新 $\delta$ 子集，因而坍缩了 $\vartheta$。所以 $A$ 正是 $\vartheta$ 的坍缩段。这里允许 $\delta=\kappa$，只在排除强除子时才用严格不等式。

由 $a$ 导出 $F(X)=a(X)$，$X\subseteq\delta$，$X\in A$。在星号商上取
$$
 [v,f]\longmapsto a(f)(v),\qquad v<\lambda .
$$
各个第 $n$ 型有界测试在 $\delta$ 上由小关系给出，故该图有定义且保持相应真值。常值像包含 $a[A]$，从而在第 $n$ 型共尾，有一级反射。像还含 $\lambda$ 以下各支撑及 $r$，故含 $\kappa$ 以下全部输入和 $p$，由 $N$ 的健全性即为满射。这给出 $N=\operatorname{Ult}_*(A,F)$，见 [SZ 2.1](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=27)。

再写 $\nu=(\lambda^+)^N$，同样允许高度。需取的是被动低商
$$
 J_\nu=\operatorname{Ult}_0(J_\vartheta,F).
 \tag{5}
$$
从右向左，低函数的值域已有 $\delta$ 长的传递包络，故在像中用 $\lambda$ 可枚举，求值落在 $J_\nu$。反向给 $x\in J_\nu$。

* 若 $r_n(A)=\vartheta$，由 $J_\nu\subseteq H_N^n$ 和 $a$ 在第 $n$ 型共尾，取 $u\in J_\vartheta$ 使 $x\in a(u)$。在 $J_\vartheta$ 中以 $\delta$ 枚举 $u$，将枚举送出，$x$ 就在某个低于 $\lambda$ 的支撑上取到。若 $\vartheta$ 为段高，取任何含 $u$ 的有界层，用可接受性取得相同枚举。
* 若 $\vartheta<r_n(A)$，此时 $a(\vartheta)=\nu$。因为 $\vartheta$ 是真后继基数，$J_\vartheta$ 中的全体较小满射和 $\vartheta$ 的基数性一起送出。像 §2 那样把求值 $x=h_N(v,r)$ 的证书收进一个共同像界。在 $A$ 中以 $J_\vartheta$ 为值域，用同一有界核制表，失败时补零。$J_\vartheta\in H_A^n$，故所得函数图是 $A$ 的集合。其定义域是 $\delta$，值域在 $J_\vartheta$ 中有界。否则取各值的出现层号，再按 $J_\vartheta$ 上的规范序为每个层号取一张 $\delta$ 长的枚举，合起来坍缩 $\vartheta$。由可接受性该图就在 $J_\vartheta$。其像在 $v$ 处的值为 $x$。

两商的内部序列也由相同点态测试给出。式 (5) 正是[原鼠凝聚篇 §1](MS_PROTO_CONDENSATION.md)对 $M=(J_\nu,F)$ 所要用的相干性。$F$ 的高输入域未扩大。

## 5　第二只壳只需辨认到 $\delta$ 的后继

写 $b:B\simeq H_N(\delta,p)$，$d=b^{-1}a$，$r'=d(p_A)$。$B$ 的壳也在第 $n$ 型共尾，$d$ 在该型一级保真，$A$ 是 $H_B(\delta,r')$ 的坍塌。与式 (1) 一样，$r_{n+1}(B)=r_\omega(B)=\delta$。同型和弱可迭代性由壳定理与普通凝聚取得。

[强除子的定义](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=53)要求 $H_N(\delta,p)$ 里各集合在 $\delta$ 上的迹都在 $A$ 内。因为 $b,d$ 固定 $\delta$ 以下，这等价于
$$
 \mathcal P(\delta)\cap A=\mathcal P(\delta)\cap B .
 \tag{6}
$$
若式 (6) 成立，$p_A$ 给出的缺失测试沿 $d$ 保持，故 $r'\in P_B^{n+1}$。反之，若 $r'\in P_B^{n+1}$，直接对 $B$ 和这个好参数用 Zeman 9.2.15，便得式 (6)。所以使用强性只需判定 $r'$ 是不是好参数，不必先求出 $p_B$ 的所有坐标。

**若不强，则 $A\in B$。** 说明这比 $A$ 的一份外部代码更强。令 $\xi=(\delta^+)^B$，仍允许取高度。先证
$$
 J_\xi^B=J_\xi^N .
 \tag{7}
$$
若 $b(\delta)=\delta$，用 $B$ 中从 $\delta$ 到低传递闭包的枚举，逐项固定 $J_\xi^B$，再按带行的层递归得到式 (7)。若 $b(\delta)>\delta$，取共尾多个 $\gamma<\xi$ 使 $B\Vert\gamma$ 投射到 $\delta$。这样的段确实共尾。给任意 $\delta<\eta<\xi$，在 $B$ 中以 $\delta$ 枚举 $J_\eta^B$，取相对于这张枚举的对角子集。它在 $B$ 中却不在 $J_\eta^B$，由可接受性已在 $J_\xi^B$，首次出现层的前一段可作 $\gamma$。投射的下界由 $\delta$ 的低子集正确性给出。

在每个这样的段上，$b$ 限制为到 $N\Vert b(\gamma)$ 的完全初等图，源健全且最终投射为 $\delta$。按 §4 开头的凝聚计算，源是目标的真段。取并得式 (7)。这个论证只需真段的健全性，没有预先把 $B$ 判为健全。

若式 (6) 失败，$B$ 比 $A$ 多一个 $\delta$ 子集。由式 (7) 和 $A$ 的初段性，$\xi>\operatorname{ht}(A)$。于是 $A$ 连同顶行和有限参数均在 $B$ 中。这给[选取篇 §1](MS_DIVISOR_TAIL.md)一份直接可用的广义见证。若 $\delta=\kappa$，则 $B=N$，由 §4 的下一层新子集知除子一定不强。

综上，式 (3) 的截面用于最高一级的对角化，式 (6) 只用好参数的普遍性，式 (7) 给出不强时的实际见证。这三步分别替代了原证明中使用核心的第二次商、逐项比较参数长度、寻找首个新增坐标的需要。
