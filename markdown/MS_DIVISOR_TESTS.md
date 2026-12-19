# 弱除子提供两张相容的判定表

承接[原鼠凝聚](MS_PROTO_CONDENSATION.md)和[低函数闭点](MS_DOMAIN_CLOSURE.md)。[SZ 3.12，第 81–83 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=81) 中需把一项强性失败从普通行送到原鼠，再在较低行变回普通语言。本篇尝试改用带集合界的判定。每一边只须保留一个方向，正反两张表合起来才判定准确。对这一步不需要从广义坚实性见证重构标准见证。

## 1　两个壳和一个缺失集合

在 $W$ 内工作。沿用[原鼠凝聚篇](MS_PROTO_CONDENSATION.md)的 $N=N_\tau$、$\kappa$。置 $n=n_\tau$，$r_{n+1}(N)=\kappa<r_n(N)$。记
$$
 H_N(\delta,t)=\operatorname{Hull}_{\Sigma^{(n)}_1}^{N}(\delta\cup\{t\}),\qquad p=p_N.
$$
第二个实参是一个有限参数。$N$ 为 pluripotent 时 $n=0$ 且本题为 A 型，仍用相同记法。

给定除子 $(\delta,q)$，$r=p\setminus q$。按 [SZ pp. 25–26](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=25)，$\delta\le\kappa$，$H_N(\delta,r)$ 在第 $n$ 型共尾，它在 $\delta$ 及以上的最小序数 $\Lambda$ 满足 $\kappa<\Lambda<r_n(N)$，且 $q=p\cap\Lambda$。取逆坍塌
$$
 a:A\simeq H_N(\delta,r),\qquad
 b:B\simeq H_N(\delta,p),\qquad
 d=b^{-1}a,\qquad r'=b^{-1}(r).
$$
$A$ 就是该除子的小段，$a(p_A)=r$，$r_{n+1}(A)=r_{n+1}(B)=\delta$。两壳都包含 $\delta$ 以下各序数。若 $\delta=\kappa$，$B=N$。若 $\delta<\kappa$，$B$ 是把全部标准参数加入的另一份壳，不能直接把它说成原序列上的段。

由[小段篇 §5](MS_DIVISOR_HULL.md)直接用参数普遍性，
$$
 (\delta,q)\text{ 强}\quad\Longleftrightarrow\quad
 \mathcal P(\delta)\cap A=\mathcal P(\delta)\cap B
 \quad\Longleftrightarrow\quad r'\in P_B^{n+1}.
 \tag{1}
$$
这里保留 [SZ 式 (13)](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=53)，不需该文 2.22 的完整参数长度判据。不强时还有 $A\in B$。若 $\delta=\kappa$，$B=N$，$A$ 的下一层已经出现新的 $\kappa$ 子集，故除子一定不强。

以下两个读法是式 (1) 的直接后果。

* **强时有缺失。** $A$ 中的标准参数见证一个缺失的 $\delta$ 子集。按 $a$ 在输入 $<\delta$ 处的保真，有一个固定的 $\Sigma^{(n)}_1$ 公式 $\psi$，使
$$
 X=\{x<\delta:N\models\psi(x,r)\}\notin B .
 \tag{2}
$$
$A$ 中没有这张表，式 (1) 保证 $B$ 也没有。允许额外的有限低参数，可并入输入。
* **不强时所有单项测试都有表。** 由式 (1) 有 $r'\notin P_B^{n+1}$。以 $r'$ 和低参数给出的任意固定 $\Sigma^{(n)}_1$ 测试，在 $\delta$ 的有限幂上的真值集都属于 $B$。先按低配对取一元表即可。这个断言不要求 $B$ 自身健全。

## 2　从不强的除子搬出什么

令 $\beta=b(\delta)$，则 $\delta\le\beta\le\Lambda$，因为 $a(\delta)=\Lambda$ 且 $d(\delta)\ge\delta$。给一对 $\Sigma^{(n)}_1$ 测试 $\psi_+,\psi_-$，参数为 $r$ 及 $\delta$ 以下的有限多个序数。假定对 $\beta$ 以下输入它们不会同时成功，允许两者都失败。若除子不强，取 §1 第二项给出的两张表并经 $b$ 送入 $N$，得到
$$
 T_+,T_-\in H_N(\delta,p),\qquad T_+\cap T_-=\varnothing,\qquad
 N\models\psi_\pm(y,r)\ \Longrightarrow\ y\in T_\pm
 \quad(y<\beta).
 \tag{3}
$$
输入为有限元组时，在 $\delta$、$\beta$ 的配对下用同一公式。两张源表不交由 $b$ 的正向保持得到。若目标有成功却落在对应表外，连同该表和 $\beta$ 作参数，“存在这样的输入和成功证书”是一个 $\Sigma^{(n)}_1$ 断言。这里 $\beta\le\Lambda<r_n(N)$，所以低输入可以在第 $n$ 型取。反射到 $B$ 违反制表方式。由此得式 (3)。并未要求 $b[\delta]$ 枚举 $\beta$。

特别地，在目标上有一方必成功的输入处，$T_+$ 就是精确判定。若只有一张表，额外的正例会使下面的读取失效。

## 3　对一张原鼠行写出两项测试

现在设 $M=(J_\nu,F)$ 为 $N$ 所选的原鼠行，也允许 $M=N$ 为全顶行。为免与竞争除子混淆，记
$$
 c=\operatorname{crit}F,\qquad \lambda=F(c),\qquad
 \vartheta=\vartheta(M),\qquad q_0=p_M,\qquad r_0=p\setminus q_0 .
$$
已选行来自除子时 $r_0$ 是这个除子的高参数，若 $M=N$ 则 $r_0=\varnothing$。考虑另一除子 $(\delta,q)$，其中 $c<\delta$，$q$ 为 $q_0$ 的低端部分，允许相等。令 $s=q_0\setminus q$。则 $r=r_0\cup s$，给定两段长度即可拆分。$\delta$ 是 $W$ 中的极限基数，故 $\vartheta\le(c^+)^W<\delta$。已选行为真除子时 $H_N(\delta,r)$ 包含 $H_N(c,r_0)$，故 $\Lambda\le\lambda$。若 $M=N$，由顶行读出 $\lambda$ 也得同一不等式。

固定相干结构语言的通用一级公式 $\exists z\,D(z,x,s)$，其中 $D$ 是有界核。$x$ 编入公式号、有限个低序数及必要的标签。我们不把无界搜索的否定写成一级存在式。改用 $\eta,\gamma<\vartheta$ 作为两个额外输入。要求在 $J_\gamma$ 中有对 $c$ 的某个子集的良序码 $Z$ 及其与 $\eta$ 的序同构。码按 $c$ 上的配对写成一元集合，连同载体一起编码。在 $M$ 中由 $F(Z)$ 算出像良序的序型 $\eta^*$。设
$$
 \begin{aligned}
 D_+(\eta,\gamma,x)&\iff \text{有上述码及像的计算，且 }
           \exists z\in J_{\eta^*}\ D(z,x,s),\\
 D_-(\eta,\gamma,x)&\iff \text{有上述码及像的计算，且 }
           \forall z\in J_{\eta^*}\ \neg D(z,x,s).
 \end{aligned}
 \tag{4}
$$
$J_{\eta^*}$ 用被动层，矩阵中的顶谓词仍读 $F$。自由参数不要求属于这份见证界。这里的 $\eta^*$ 是低商图 $i:J_\vartheta\to J_\nu$ 的 $i(\eta)$，与码的选择无关。理由是小层里已有一张真正的同构，低商把这张同构送到像关系的同构。对任一 $\eta<\vartheta$ 都有某个这样的 $\gamma<\vartheta$，因为 $J_\vartheta$ 中每个这样的序数可用 $c$ 的子集编号。各 $J_{i(\eta)}$ 共尾于 $J_\nu$，由低商中项的常值集合界得出。

两项都是 $M$ 上的 $\Sigma_1$ 测试。层的计算、序同构、顶行的正例及像序型的同构都只需存在一份证书，最后一步在已给的集合上作有界检验。对 $M$ 来自除子的情形，由 [公式换算篇式 (3)](MS_PROTO_FORMULAS.md) 译成 $N$ 上的 $\Sigma^{(n)}_1$ 测试，参数为 $r_0,s$ 及 $c,\vartheta$ 以下或等于它们的固定辅助序数，均在 $r$ 和 $\delta$ 以下有限参数的许可内。$M=N$ 时直接使用。把 $\eta,\gamma<\vartheta$ 的检验放在两式中，非法时均拒绝。若 $\beta=\lambda$，有限元组仍只用 $\lambda$ 以下的码。

假定 $(\delta,q)$ 不强。对式 (4) 用式 (3)，只保留 $T=T_+\subseteq\lambda$。由 [公式换算篇 §4](MS_PROTO_FORMULAS.md)，有固定的一张低函数 $f$ 和有限元组 $u$ 使
$$
 T=F(f)(q_0,u),\qquad f\in J_\vartheta,\qquad u\in\delta^{<\omega}.
 \tag{5}
$$
这里把 $T$ 作为 $H_N(\delta,p)$ 中的**单个元素**，并非声称这个壳含有全部子集。全顶行情形把 SZ 2.14 额外需要的 $c$ 放入 $u$。以下只在 $D_+$、$D_-$ 确有一项成功之处使用这张表。

## 4　用低行自己的界读回一张缺失集合

设有较早的行 $M_i=N_{\tau_i}(c,q_{0i})$，图 $e_i:M_i\to M$ 按相干语言有界初等，逐点固定 $\tau_i$ 以下，送 $q_{0i}$ 到 $q_0$。在 $N_i=N_{\tau_i}$ 中有一个**强**除子 $(\delta_i,q_i)$，$c<\delta_i\le\delta$，$e_i(q_i)=q$。令 $\vartheta_i=\vartheta(M_i)$，$s_i=q_{0i}\setminus q_i$。要求式 (5) 的 $f$ 在该行可用，且 $u$ 各项都低于 $\delta_i$。这些要求如何同时取得见[选取的稳定性](MS_DIVISOR_TAIL.md)。

以 $(\delta_i,q_i)$ 在 $N_i$ 中重作 §1 的两只壳，记为 $A_i,B_i$，高参数 $r_i=p_{N_i}\setminus q_i$。取
$$
 T_i=F_i(f)(q_{0i},u).
$$
由 SZ 2.13 的反向读法，$T_i\in H_{N_i}(\delta_i,p_{N_i})$。事实上 $f$ 可由基底小段的标准参数和一个低于 $c$ 的输入取得。$e_i(T_i)=T$，由顶行取值及低参数固定得到。把 $T_i$ 沿 $b_i$ 拉回到 $B_i$，称为 $T_i'$。对 $x<\delta_i$，$\eta,\gamma<\vartheta_i$，每个低坐标在这两次映射中均固定，因为
$$
 \vartheta_i\le(c^+)^W<\delta_i\le\kappa<\tau_i .
$$

只看 $J_\gamma$ 中真有相应码和序同构的 $\eta,\gamma$。这个检验在 $B_i$ 可作，因为 $\gamma<\delta_i$，整个相应层都已固定。此时 $M_i$ 中也可用 $F_i$ 在该码上取值。连同序同构取像，$e_i$ 把实际的见证界 $J_{i_{F_i}(\eta)}$ 送到目标的 $J_{i_F(\eta)}$。因此式 (4) 最后的有界判定在两边完全相同。式 (3) 保证
$$
 \langle\eta,\gamma,x\rangle\in T_i'
 \quad\Longleftrightarrow\quad
 M_i\models\exists z\in J_{i_{F_i}(\eta)}\,D(z,x,s_i).
 \tag{6}
$$
这一式并不宣称 $e_i$ 反射无界的一级存在句。右端的界随 $\eta$ 变动，而且只能使用低行自己的 $\vartheta_i$ 以前的码。

在 $B_i$ 中取满足下面条件的 $x<\delta_i$。存在 $\eta,\gamma<\vartheta_i$，码有效且式 (6) 左端为真。对码的检验以 $J_{\vartheta_i}$ 中给出的较小层及同构为界，故只用有界分离。由这些界在 $M_i$ 中共尾，得到的正是
$$
 \{x<\delta_i:M_i\models\exists z\,D(z,x,s_i)\}\in B_i .
$$
但式 (2) 在 $N_i$ 给出一份以 $r_i$ 为参数的缺失测试。按 [公式换算篇式 (1)](MS_PROTO_FORMULAS.md)，把这份测试译到 $M_i$，用到的参数正是 $s_i$、$\vartheta_i$ 和公式号。后两项可编码成低于 $\delta_i$ 的输入。取相应截面，刚才的集合就在 $B_i$ 内给出了式 (2) 所排除的集合，矛盾。

因而只要一列这样的低行最终能使用每张给定的低函数和每个给定的低参数，目标竞争除子就不可能失去强性。本论证没有把一张不一定共尾的图升级成一级初等图。
