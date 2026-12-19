# 厚壳的可数测试如何同时反射

这是 [JS Lemma 4.31，第 19–22 页](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=19) 的非坍缩情形。若 $W$ 有最大基数，直接用[共同来源篇 §1](MS_JOINT_SOURCES.md)中的一个厚壳。以下设 $W$ 的基数在 $\Omega$ 中无界，$S=S(W)$ 为其堆栈。只使用构造中允许的临界点，不把目标处的弱覆盖用于这次计算。

要证的是 $\operatorname{Def}^W$ 的序数序型至少为 $\tau$。写 $H(X)$ 为 $S$ 上用 $X$ 的有限参数生成的一阶壳。工作高度 $\Omega$ 正则，满足
$$
 \tau^{++}<\Omega,\quad 2^{<\tau}<\Omega,\quad
 2^{\mathfrak c}<\Omega,\quad (\forall\alpha<\Omega)\ |\alpha|^\omega<\Omega.
$$
$\tau$ 正则，$\tau^+$ 是允许的临界点共尾度。这里的额外大小界由[认证篇 §3](MS_CERTIFICATION.md)的取法给出。厚集闭于少于 $\Omega$ 项的交，厚壳在 $\Omega$ 中共尾，$W$ 在 club 多个点有壳性质。这三项使用 JS 4.16、4.25 和 4.27。

## 1　制造遗漏位置

反设 $D=\operatorname{Def}^W\cap\Omega$ 序型小于 $\tau$。由于 $\Omega$ 正则，$D$ 有界。先对 $\sup D+1$ 以下每个不在 $D$ 的序数选一份省略它的强厚壳，交这些生成集得 $\Gamma_0$。保持强厚性并递减地取 $\Gamma_\xi$，令
$$
 b_\xi=\min\big((H(\Gamma_\xi)\cap\Omega)\setminus D\big).
$$
后继再交一份省略 $b_\xi$ 的生成集，极限直接取交。于是 $b_\xi\ge\xi$ 且严格递增。每个 $H(\Gamma_\xi)$ 中严格小于 $b_\xi$ 的序数都在 $D$ 中。

取极限 $\nu$，满足 $\xi<\nu\Rightarrow b_\xi<\nu$。断言 $\nu\notin H(\nu\cup\Gamma_{\nu+1})$。否则写 $\nu=t(\vec c,\vec a)$，其中 $\vec c$ 是 $\nu$ 以下有限列，$\vec a$ 来自 $\Gamma_{\nu+1}$。取 $\xi<\nu$ 使 $\vec c$ 的各项均小于 $b_\xi$。在 $H(\Gamma_\xi)$ 内由初等性另取 $\vec c'$ 使
$$
 \max\vec c'<b_\xi,\qquad b_\xi<t(\vec c',\vec a)<b_{\nu+1}.
$$
空参数时略去第一个条件。两个界点均在这个壳中。现在 $\vec c'$ 的各项在 $D$，故新值属于 $H(\Gamma_{\nu+1})$，又不在 $D$，与 $b_{\nu+1}$ 最小矛盾。此处选 $\Gamma_0$ 时已经把 $D$ 全部置于 $b_0$ 以前。

在这些闭点与有壳性质的点的交中，取外部共尾度 $\tau^+$ 的平稳集 $A$。对 $\nu\in A$ 记
$$
 \sigma_\nu:N_\nu\simeq H(\nu\cup\Gamma_{\nu+1}).
$$
它固定 $\nu$ 以下各序数，$\operatorname{crit}\sigma_\nu=\nu$，且 $\sigma_\nu(\nu)\le b_{\nu+1}$，因为这个壳中有 $b_{\nu+1}\ge\nu$。由壳性质，$W$ 中 $\nu$ 的子集都在 $N_\nu$。反过来在 $N_\nu$ 中的这类集合 $X$ 等于 $\sigma_\nu(X)\cap\nu$，由堆栈不添有界子集得到它在 $W$ 中。因此可以用 $\sigma_\nu$ 测试 $W$ 的实际低表。

## 2　不通过较高底层解读较低底层

按[自然截点篇](MS_FIRST_SEGMENT.md)取得最早未被吸收的非 Z 型截点，再按[额外坐标篇](MS_EXTRA_COORDINATE.md)确定实际送测的行 $F_\nu$。在问题截点 $v$ 是生成元且在 $W$ 内非基数时，可送测多一个坐标的临时头，也可在[两个高度方案](MS_TWO_HEIGHTS.md)中直接送测 $F_v$。后一情形 $b(F_v)=v$，因子图在 $v$ 以下逐点固定，底恰为 $W\parallel v$ 的相应限制。其余情形送测原候选。记其 MS 行号为 $\ell_\nu$，所需坐标界为 $b(F_\nu)$，见[认证篇 §1](MS_CERTIFICATION.md)。这些界都不高于 $\sigma_\nu(\nu)$。对每张低表 $X$ 和所用支撑 $a$，
$$
 a\in F_\nu(X)\quad\Longleftrightarrow\quad a\in\sigma_\nu(X).
 \tag{1}
$$
第二型的补全坐标按认证篇 §4 的因子图计算。这里只要 $\sigma_\nu$ 在低函数上有定义，未假定它来自一个对可数列闭合的壳。

反设在平稳多个位置有这样一行却不满足认证篇式 (1)–(2)。每处挑一个反例，记坐标列为 $p_\nu:I_\nu\to b(F_\nu)$，所选低表为 $X^\nu_k$。枚举全部有限支撑为 $a^\nu_n$，按 $I_\nu$ 的同一套有限编号读。有限项或空项情形用有效编号的子集处理。

把下列数据着色，使它们在同一个平稳子集上恒定。

* $I_\nu$、坐标的顺序、低于 $\nu$ 的位置以及相应的低值。低值只有可数多个，先压低它们的共同界，再用 $|\alpha|^\omega<\Omega$ 固定全列。
* 每张表的元数，以及所有匹配元数的 $(n,k)$ 上的真假值 $a^\nu_n\in\sigma_\nu(X^\nu_k)$。
* 对所有 $s\subseteq I_\nu$、实数 $r$ 和 $\Sigma_1$ 公式，记录
$$
 C_{\sup p_\nu[s],\Omega}\models\varphi(r,s,p_\nu).
 \tag{2}
$$

前两项中实数着色至多 $\mathfrak c$ 种，最后一项至多 $2^{\mathfrak c}$ 种。所以一次取平稳常值纤维就够。特别地式 (2) 的每个 $s$ 都在相应的实际底层计算，不把关于小底层的存在量词换成关于大底层的同名量词。

还要保证将来得到的是**截止到临界点**的等价。对 $\delta<\Omega$，遍历取值在 $\delta$ 以下的可数列、它们的子列、实数和公式。对每个在高度 $\Omega$ 成功的询问，取包含证书的某个足够早的高度。总数严格小于 $\Omega$，故有共同严格上界 $h(\delta)<\Omega$。将平稳集与闭于 $h$ 的 club 相交。于是若 $\xi,\nu$ 都在此集且 $\sigma_\xi(\xi)<\nu$，关于 $p_\xi$ 的式 (2) 可以把 $\Omega$ 换为 $\nu$。向上由端延伸，向下用 $h$。由认证篇 §2，$\Omega$ 与全高的读法也相同。

## 3　对角的真假如何变成跨两个位置的测试

写
$$
 \sigma_\nu(X^\nu_k)=t_k^\nu(\vec c^\nu_k,\vec d^\nu_k)^S,\quad
 \vec c^\nu_k\in\nu^{<\omega},\quad
 \vec d^\nu_k\in\Gamma_{\nu+1}^{<\omega}.
$$
因为 $\operatorname{cf}\nu>\omega$，可再压低所有 $\vec c^\nu_k$ 的共同界，固定整列 $t_k,\vec c_k$。不要固定高参数 $\vec d_k^\nu$。把所有 $k$ 和长度合适的 $\vec a,\vec c$ 来自 $D$ 的测试
$$
 \vec a\in t_k(\vec c,\vec d_k^\nu)^S
 \tag{3}
$$
作为一张表。约定未定义时为假。输入数至多 $\max(\omega,|D|)<\tau$，故由 $2^{<\tau}<\Omega$ 还能固定整张表。这一步只给出在 $D$ 上一致。

从最后的平稳集中取 $\xi<\nu$，要求 $b_{\xi+1}<\nu$。则
$$
 \sigma_\xi(X_k^\xi)=X_k^\nu\cap[\sigma_\xi(\xi)]^{m_k}.
 \tag{4}
$$
否则，在 $b_{\xi+1}$ 以下有一组支撑能区分用 $\vec d^\xi_k,\vec d^\nu_k$ 的两个项。确实，$\sigma_\xi(\xi)\le b_{\xi+1}<\nu$，故在这些支撑上 $X_k^\nu$ 与 $\sigma_\nu(X_k^\nu)$ 同值。把低参数 $\vec c_k$ 也改写为变量，原参数低于 $\xi$，所以所有待求坐标都可限在 $b_{\xi+1}$ 以下。两份高参数和界点本身都在 $H(\Gamma_{\xi+1})$。由初等性，此壳中有同样的分歧见证。壳中所有低于该界的序数都在 $D$，矛盾于式 (3)。

现在令 $g(p_\nu(i))=p_\xi(i)$。次序和低值由第一项着色保证，值均低于 $\nu$。对每种匹配的 $n,k$，
$$
 a_n^\nu\in F_\nu(X^\nu_k)
 \ \Longleftrightarrow\ a_n^\xi\in\sigma_\xi(X^\xi_k)
 \ \Longleftrightarrow\ a_n^\xi\in X^\nu_k .
$$
前者由式 (1) 及常值真假表，后者由式 (4)。式 (2) 及闭点给出所有底层所需的 Chang 等价。故 $g$ 就是一张认证图，违反反例选取。

## 4　这一证明的确切结论

在遗漏高度的反设下，若平稳多个位置都有未被吸收的合格初段，就不能在这些位置逐个找出失败的可数测试。按[构造篇 §4](MS_ARRAY.md)的应用次序，直接行通过时用阶段定位及两个头的唯一性，临时行通过时用[缺失截面的直接比较](MS_OPENING_SLICE.md)。若在非基数生成元处直接送测 $F_v$，则在其通过时改用[配对树 §6](MS_TWO_HEIGHT_TREES.md)的矛盾。因此在这些迭代输入成立时，非坍缩情形得到 $\operatorname{otp}(\operatorname{Def}^W\cap\Omega)\ge\tau$。本篇只使用厚壳的三个前提及读入的候选，不独立证明它们。
