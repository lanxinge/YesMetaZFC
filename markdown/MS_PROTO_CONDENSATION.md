# 原鼠的凝聚可以只作一次普通凝聚

接[局部方阵篇 §§2–4](MS_LOCAL_SQUARE.md)。按 [Schimmerling–Zeman，简称 SZ，pp. 49–52](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=49) 的记号说明引理 2.19、2.20 在本题的共同证明。两种目标的顶行都给出同一类求值。关键是把**求值所用的小段**同插值的相干结构分开，前者已在原序列上。该段的投射界能排除 SZ 第 50 页末开始的整个分支。

## 1　两种目标的一张低图

在 $W$ 中令 $\sigma<\tau$ 属于[避行 club](MS_INDEX_TRANSLATION.md) $T$，$N=N_\tau$ 是 $\tau$ 的坍缩段。记 $J_\alpha$ 为带相应内部序列的被动层。用 $r_m(P)=\omega\rho^m_P$ 表示真实序数投射。本篇 $\mu$ 表示严格低于 $\kappa$ 的扩张子临界点。给定目标 $M=(J_\nu,F)$，$\mu=\operatorname{crit}F$，$\lambda=F(\mu)$，$\vartheta$ 为给出全部输入的最短层高，即
$$
 \operatorname{dom}F=\mathcal P(\mu)\cap J_\vartheta .
$$
按 [SZ pp. 13、25–30、36–37](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=25)，用以下两种实例。

* 若 $M=N(\mu,q)$ 来自一个除子，则先对 $N$ 在相应次数用 $\mu$ 以下序数和剩余参数 $p_N\setminus q$ 取壳。[小段篇 §§1–4](MS_DIVISOR_HULL.md)用截面和对角集将坍塌 $P$ 认作 $\vartheta$ 的坍缩段，逆坍塌 $\pi:P\to N$ 给出 $F$。用的是 $\pi$ 在 $P$ 的 $\mu$ 子集上的限制，$\vartheta=(\mu^+)^P$。
* 若 $M=N$ 是未选到强除子的 pluripotent 段，$F$ 就是其顶行。这次取 $P=J_\vartheta$，$\vartheta=(\mu^+)^N$，$\pi:P\to N_{\rm passive}$ 为这条行的低商图。相干性给出该目标，参数 $q=p_N$。本题的全顶行都是 A 型，Dodd 参数在这里就是普通参数，见 [SZ p. 30](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=30)。

两个实例中，$J_\nu=\operatorname{Ult}_0(J_\vartheta,F)$，$\nu$ 是 $\lambda$ 的后继位置。对一个真段 $R\in J_\vartheta$，$\pi(R)$ 都是 $N$ 的实际段。第二种情形在被动目标中读内行，第一种情形用保真图对给定集合初段的相对化。另有 $\vartheta\le(\mu^+)^M\le\kappa$。这些陈述只涉及集合图，不需要一只以 $M$ 为根的可迭代前鼠。

## 2　先在原序列取小段

给定[插值步骤](MS_WIDTH_ONE.md)中的相干结构 $\bar M=(J_{\bar\nu},\bar F)$ 和图
$$
 e:\bar M\longrightarrow M,\qquad e\restriction\sigma=\mathrm{id},\quad
 e(\sigma)=\tau,\quad \sigma=(\kappa^+)^{\bar M},\quad e(p_{\bar M})=q.
$$
它在相干结构语言中有界初等，$\bar M$ 健全且坚实，$r_1(\bar M)=\kappa$。这些条件在 [SZ 3.10，第 77 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=77) 是由插值前的生成性、粗商以及逐个广义坚实性见证得到的。$e$ 不共尾，否则为一级初等，目标由 $\kappa$ 以下序数及 $q$ 一级生成就会使 $e$ 满。

先核对 [SZ 第 37 页 A)–D)](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=37) 对被动底的要求。给 $\bar M$ 的一个内部带行初段，连同层号、层构造及谓词的实际限制一同取出。$e$ 送它到 $M$ 中相应的实际初段。对该集合结构的每一个固定公式相对化，$e$ 在段上完全初等。故普通前鼠条件、逐个有限级的健全性和坚实性见证都反射回来。这里只检验真初段，对 $\bar F$ 仍只假定相干性。

记 $\bar\lambda=\bar F(\mu)$，$\bar\vartheta=\vartheta(\bar M)$。在 $J_\sigma^{\bar M}$ 中的集合均有从 $\kappa$ 出发的传递闭包枚举。因为 $e$ 逐点固定该定义域，对枚举值按隶属归纳便知它固定整个集合。再沿内部层的构造归纳，得 $J_\sigma^{\bar M}=J_\sigma^M$，低行也相同。顶行临界点是同一 $\mu$，$e(\bar\lambda)=\lambda$。凡在 $\bar F$ 定义域中的 $X$ 都是 $\sigma$ 以下的低对象，故
$$
 e(\bar F(X))=F(X).
 \tag{1}
$$
于是 $\bar\vartheta\le\vartheta$。若两者相等，则 $e$ 共尾。具体地，粗商中每个元素都可写成 $\pi(f)(a)$，其中 $f\in J_\vartheta$，$a$ 为 $\lambda$ 以下有限支撑。$\operatorname{ran} f$ 已在 $J_\vartheta$ 中，其常值像包含这个元素。若两边有相同的全部输入，低商的常值像彼此对应。确实，给定 $z\in J_\vartheta$，用 $\mu$ 上的良基关系及一个标号编码其传递闭包。对编码用式 (1)，在两个低商内解码，用有界初等性搬运具体的坍塌图即可。因此这些共同像给出共尾性。也可用 SZ 第 77 页末由输入段给出的共尾映射。故
$$
 \mu<\bar\vartheta<\vartheta\le\kappa<\sigma\le\bar\lambda .
 \tag{2}
$$
末项来自相干结构的最大基数。

在 $J_\vartheta$ 内取仍视 $\bar\vartheta$ 为基数的最长带行初段 $R$。$\mu$ 为 $J_\vartheta$ 的最大基数，故坍缩 $\bar\vartheta$ 的见证已经在其中。特别有 $R\in J_\vartheta$。$R$ 与 $J_{\bar\vartheta}$ 有相同的 $\mu$ 子集，由可接受性及首次坍缩得
$$
 \operatorname{dom}\bar F=\mathcal P(\mu)\cap R,\qquad
 r_{n+1}(R)=r_\omega(R)=\mu<r_n(R)
 \tag{3}
$$
其中 $n$ 取首次下降前的次数。若 $\bar\vartheta$ 就是段高，后继基数仍按段高的约定读。式 (3) 的上界由下一层新增的良序码给出，下界由 $\mu$ 的基数性给出。$R$ 是普通序列的真段，故此时就有健全性、坚实性和普通的分型公式换算。

**排除等号。** 若 $R$ 活动，令 $G$ 为其顶行。由[暴露真段](MS_EXPOSE_SEGMENT.md)及 [Fuchs 3.7](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheModels.pdf#page=8)，
$$
 \mu=r_\omega(R)\le r_1(R)\le s(G)<\lambda(G).
 \tag{4}
$$
最后一步用本题每个真实活动段的严格自然长度不等式，隐藏的行也已核对。因此不可能有 $\lambda(G)=\mu$。这个排除只对已经认出的 $R$ 使用。若给原鼠自身的顶行强加这个不等式来排除例外，就颠倒了推导顺序。

## 3　先移位再凝聚

令 $Q=\pi(R)$，取项商 $\bar N=\operatorname{Ult}_*(R,\bar F)$，商图记作 $j$。下式直接把形式商送进给定的真段 $Q$，
$$
 k:\bar N\to Q,\qquad
 k\big(j(f)(a)\big)=\pi(f)(e[a]).
 \tag{5}
$$
对于好函数符号，右边指 $\pi$ 作用于定义参数，按原公式取值。有限支撑可合为一个元组。$R$ 正是 $\bar\vartheta$ 的坍缩段，全部需要的点态测试都是 $R$ 中的 $\mu$ 子集，故在式 (1) 的定义域内。对任一这样的测试 $X$，
$$
 a\in\bar F(X)
 \ \longleftrightarrow\ e[a]\in F(X)
 \ \longleftrightarrow\ e[a]\in\pi(X).
$$
这里使用同一低配对。等号和隶属首先给出式 (5) 的良定义及良基性。对第 $n$ 型有界公式用相同的点态测试。右边的计算可在 $\pi$ 下相对化到**整个集合 $R$**，其图、定义参数及测试表均在 $J_\vartheta$ 内，故在 $Q$ 中得到同一真值。由此 $k$ 保持第 $n$ 型有界公式，且
$$
 k j=\pi\restriction R .
 \tag{6}
$$
所用的分型 Łoś 定理及 $j$ 在第 $n$ 型的共尾性见 [SZ 第 14 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=14)。这里用 $j$ 的共尾性保证该型元素有相应的低型代表。对 $k$ 不需要断言同样的共尾性。

由坐标投影 $k\restriction\bar\lambda=e\restriction\bar\lambda$，且 $k(j(\mu))=\pi(\mu)=\lambda$。这里 $j(\mu)=\bar\lambda$，低商由相干性算出。即使 $\sigma=\bar\lambda$，仍得 $\operatorname{crit}k=\sigma$ 和 $k(\sigma)=\tau$。若 $R$ 活动，式 (4) 使 [SZ 1.5](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=20) 的普通同型结论适用。正次数用二级保持，零次时 $j$ 共尾，且任何 $\mu$ 长函数在 $R$ 的不可达基数 $\lambda(G)$ 中取值都在那里有界，所以 $j$ 在该点也共尾。被动时直接用被动语言。

**零次时直接证 $k$ 保基数。** 复用[终止篇 §4](MS_TERMINATION.md)的交换式。保基数是 [SZ 1.6](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=21) 不能从有界保真中直接删掉的要求。给定 $\bar N$ 的无穷基数 $\gamma$。写成 $j(f)(a)$，其中 $f\in R$，可在名上把非序数值改成零。由函数值域取 $\delta\in R$ 使 $\gamma\le j(\delta)$。可取值域的并，不要求严格上界。令 $\xi=|\delta|^R$，在 $R$ 取一张 $\xi\to\delta$ 的满射。其 $j$ 像给出
$$
 \gamma\le j(\xi),\qquad k(j(\xi))=\pi(\xi)\in\operatorname{Card}^Q .
$$
后一项用式 (6) 以及 $\pi$ 对集合 $R$ 的相对化。等号情形直接完成。若 $\gamma<j(\xi)$，它在 $J_{j(\xi)}^{\bar N}$ 中仍为基数。该层及其层号由 $j$ 搬自 $R$ 中的 $J_\xi$ 计算，故 $k$ 把它送到 $J_{\pi(\xi)}^Q$。在这两个集合层上相对化基数判定即得 $k(\gamma)$ 在后者是基数。因 $\pi(\xi)$ 是 $Q$ 基数，可接受性把 $Q$ 中任何较低的坍缩图放入该层，故 $k(\gamma)$ 在 $Q$ 中仍为基数。有限情形固定。若 $n>0$，普通一级公式已可在该型保真范围中读出。

**认出原鼠。** 现在才对 $\bar M$ 和它的对应商用[公式换算篇 §§1、5](MS_PROTO_FORMULAS.md)的投射与参数计算，对应 SZ 2.16(a)–(c)。低被动结构相同，源 $R$ 的次数由式 (3) 给定，且 $\mu<r_1(\bar M)$，所以
$$
 r_{n+1}(\bar N)=\kappa<r_n(\bar N),\qquad
 p_{\bar N}=j(p_R)\cup p_{\bar M},\qquad
 \bar N\text{ 在 }\kappa\text{ 以上健全}.
$$
标准参数的两段分别满足 $j(p_R)\subseteq[\bar\lambda,\operatorname{ht}(\bar N))$ 和 $p_{\bar M}\subseteq\bar\lambda$。这里还用 $R$ 是真实健全段，其标准参数有坚实性见证，见 SZ 第 37、45–47 页。$J_{\bar\lambda^+}^{\bar N}$ 就是 $\bar M$ 的被动载体，故 $\sigma$ 为 $\bar N$ 中的 $\kappa$ 后继。

对式 (5) 使用[局部凝聚篇 §§2–3](MS_LOCAL_SQUARE.md)的普通凝聚。$Q$ 健全，核心情形只能给恒等。内部测度商不健全。行号 $\sigma$ 处没有行。于是 $\bar N\triangleleft Q\unlhd N$，按投射和后继位置有 $\bar N=N_\sigma$。

最后，在 $\bar N$ 中对 $\mu$ 以下序数及 $j(p_R)$ 取第 $n+1$ 级壳。由 $R$ 的生成性及 $j$ 的分型共尾性，这正是 $\operatorname{ran}j$。该像在第 $n$ 型共尾，像中不小于 $\mu$ 的最小序数为 $j(\mu)=\bar\lambda$。又 $p_{\bar M}=p_{\bar N}\cap\bar\lambda$。这逐项满足 [SZ 第 25–26 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=25) 的除子判据。壳导出的行在 $X\subseteq\mu$ 上给出 $j(X)=\bar F(X)$，因而
$$
 \bar M=N_\sigma(\mu,p_{\bar M}).
$$
凝聚的目标始终是普通段 $Q$。强除子闭性及其它选择的排除见[有界低迹](MS_DOMAIN_CLOSURE.md)和[选取篇](MS_DIVISOR_TAIL.md)。本篇没有要求原鼠的部分测度去测量整个 $\bar M$。
