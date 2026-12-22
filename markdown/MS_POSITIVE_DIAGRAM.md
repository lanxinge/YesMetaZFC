# 有界时，把可数坏树的起始模型送回下方

接[回拉篇 §§1–3](MS_PULLBACK.md)。这里尝试改证 [Mitchell–Schimmerling，Claim 2.1.1](https://www.math.cmu.edu/~eschimme/papers/Published/Covering2.pdf#page=6)。原证明在上方找一只凝聚所得的前鼠。以下先构造低段内的一张关系表，再对“某个可数反例能在表中实现”使用初等性。表本身无须是前鼠。

**所得结论及边界。** 当 $S_j$ 已经良基，在有界假设下，可以把上方一个可数反例改成同样坏的可数反例，并给它两张进入 $W_j,Q_j$ 的图。第二张图是保持基数的 $n$-lifting 嵌入。这里给出制表、同步和反射的推导。§6 给出它怎样和另两篇的单树归约、复制论证接成共尾性反证。

## 1　记号和所用嵌入

写
$$
 (\pi,\kappa,\lambda,Q,S)=(\pi_j,\kappa_j,\lambda_j,Q_j,S_j),\qquad
 \zeta=\pi(\kappa),\qquad \Lambda=\sup\pi[\lambda].
$$
$Q$ 为集合型，$\rho_{n+1}(Q)\le\kappa<\rho_n(Q)$。以下用的是修正后 $S=\operatorname{Ult}_n(Q,E_\pi\!\upharpoonright\zeta)$ 为前鼠的情况。以 $\chi:C_0(Q)\to C_0(S)$ 记自然图，第三型取压扁结构。用 [MSS，§2.5 和 Lemma 3.13 的 Claim](https://arxiv.org/pdf/math/9702207#page=36) 的次数、低段一致性和 $n$-嵌入计算。这里只要求[有限修正篇式 (3)](MS_REPAIR_BOUNDS.md)的有限生成。$Q$ 的生成参数连同需要的低阶参数在 $\chi$ 下送到 $S$ 的生成参数。若起初只得到末谓词为片段的结构，须先完成 MSS 的修正，不能对片段直接用下文。

记 $r=\rho_n(Q)$、$r'=\rho_n(S)$，用到
$$
 \chi(\kappa)=\zeta,\qquad \sup\chi[r]=r',\qquad
 \chi\!\upharpoonright L=\pi\!\upharpoonright L,\qquad L=|W_j\!\upharpoonright\lambda|.
 \tag{1.1}
$$
第一、三项见[导出长商篇 §§2–3](MS_DERIVED_LOW.md)。第二项由[次数篇 §4](MS_DEGREE_ULTRAPOWER.md)取得。另有 $\Lambda$ 正是 $S$ 中 $\zeta$ 的后继或相应高度，见[导出长商篇 §4](MS_DERIVED_LOW.md)。这里采用已修正根 $Q$ 的实际商。若先得到的是原鼠，须先使用修正分解确认它和实际商的关系。

取回拉篇的 $Y$，把用到的图、固定有限参数和规范算法都放进 $Y$。反设
$$
 \sup(Y\cap\Lambda)<\Lambda,\quad\text{因而}\quad \sup(Y\cap\lambda)<\lambda .
 \tag{1.2}
$$
目标是用 $R\in L$ 作表。上方用 $\pi(R)$，下方用 $R$。每个标签是有限多个小于相应基数的序数和自然数组成的元组。**解释标签的参数不用在 $L$ 中**，只有标签间的关系要在其中。

两侧都用同一前鼠类型的自然语言。[Schlutzenberg，§1.1.3 和 Definition 2.1](https://arxiv.org/pdf/1506.04116#page=8) 的 $n$-lifting 要求保持有界公式的真值，且当 $n>0$ 时把下列谓词的真例送到真例
$$
 T_n^M(\alpha,q,t)\quad\Longleftrightarrow\quad
 \alpha<\rho_n(M),\quad t=\operatorname{Th}_{r\Sigma_n}^{M}(\alpha\cup\{q\}).
 \tag{1.3}
$$
这里用纯理论，另需的旧式固定参数并入参数组。[同文 Lemma 2.2、Remark 2.3](https://arxiv.org/pdf/1506.04116#page=9) 说明这个方向足以得到正向的 $r\Sigma_{n+1}$ 保真，且 $n>0$ 时保持基数。旧式 weak $n$-embedding 的定义有不同版本，下面不以它们之间的等价为依据。

## 2　正次数时，一份理论怎样读另一份理论

设 $n>0$。固定[回拉篇 §2](MS_PULLBACK.md)中的参数 $p$，包括低阶标准参数、有限生成式的参数和所需的规范程序。对 $\kappa<\eta<r$ 取
$$
 t_\eta=\operatorname{Th}_{r\Sigma_n}^{Q}(\eta\cup\{p\}).
$$
按[理论表篇 §2](MS_THEORY_TABLES.md)，用一个公式号及 $\eta$ 以下有限个序数指名一个元素。同时检验有值和不存在两个不同的值。由同一张表识别这些名字之间的有界真值，并可精确检验一份 $T_n(\alpha,q,t)$，只要求 $\alpha<\eta$。条目格式和所有合法实参上的等价都要检查。对于没有标记的三元组，若其界在检验范围以外，就不能据此判假。

## 3　从任意大小的名字域缩到一张低表

由 (1.2) 和[回拉篇引理 2.1](MS_PULLBACK.md)，取 $\eta$ 使 $Y\cap r\subseteq\operatorname{ran}h_\eta\subseteq\eta$。这里的 $h_\eta$ 只枚举序数，图在 $C_0(Q)$ 中。将站增大不会丢掉已取得的值。

**上方每个所需的理论界都足够低。** 给 $\alpha\in Y\cap r'$，由 $\chi$ 在投射处共尾，可在 $Y$ 中取 $\delta<r$ 使 $\alpha<\chi(\delta)$。于是
$$
 Y\cap r'\subseteq\chi(\eta).
 \tag{3.1}
$$
不要求 $\eta\in Y$，也不要求 $\alpha$ 有逐点原像。

**上方每个所需的对象都有标签。** 取 $x\in Y\cap C_0(S)$，在 $Y$ 中取 $x=[a,f]$ 及 $f$ 的本级定义参数 $q$。$q\in Y\cap C_0(Q)$，故可在 $Y$ 中取一份以 $p$ 和有限个 $\xi_i\in Y\cap r$ 唯一指定 $q$ 的本级名字。选 $v_i<\kappa$ 使 $h_\eta(v_i)=\xi_i$。由[次数 Łoś](MS_DEGREE_ULTRAPOWER.md)，把这个名字和代表的求值式合并，在上方唯一指定 $x$。用到的序数只有
$$
 \chi(h_\eta)(\chi(v_i))\quad\text{和}\quad a\subseteq\zeta .
 \tag{3.2}
$$
前者低于 $\chi(\eta)$，后者也低于 $\chi(\eta)$。这是从实际代表取得的名字，完全不需把 $a$ 写成 $\chi$ 的逐点像。

因此下方允许两类序数实参，第一类由 $h_\eta(v)$ 给出，第二类直接取任意 $u<\kappa$。用一位标志区别。上方用 $\chi(h_\eta)$ 和任意 $u<\zeta$。两侧的标签都是自然数码和低序数的有限串。标签的合法性及准确理论比较都可以在一份有界表上完成。由 $\chi(t_\eta)=t_{\chi(\eta)}(\chi(p))$，形成关系表的有界计算与 $\chi$ 交换。下方只记录以下关系。

* 标签合法，任一有界公式在合法标签组上为真。用 §2 把项代入 $t_\eta$。有界式的否定同样列入。
* 三个标签表示一个通过 §2 检验的 $T_n$ 真例，限第一项的值小于 $\eta$。
* §5 所需的低值查询。若为第三型，另加[自然长度篇式 (2)](MS_TYPE3_SHIFT.md) 的一次测度比较。

各项都由 $C_0(Q)$ 内的有界运算形成，合成一张 $\kappa$ 子集码 $R\in L$。因此 $\pi(R)=\chi(R)$。在 $\pi(R)$ 上对 $Y\cap C_0(S)$ 的标签，所有真实的 $T_n$ 三元组都被标记。这里 (3.1) 保证第一个分量在检验范围内，(3.2) 保证所有涉及的参数都能命名。下方读一个有标记的三元组，也必得到真的 $T_n$ 三元组。**从未用无标记推出全结构中为假。**

## 4　第零次的基数表

此时在 $C_0(Q)$ 直接使用[回拉篇引理 2.1](MS_PULLBACK.md) 的 $h_s$，以下改记为 $l$，避免和 §2 的固定参数混淆。由 (1.2) 有 $Y\cap C_0(Q)\subseteq\operatorname{ran}l$。特别地
$$
 \gamma=\sup(Y\cap r)<r,
$$
因为值域是结构内的集合，它所含的序数有界。以 $(v,a)$ 表示实际函数 $l(v)$ 在 $a\in[\kappa]^{<\omega}$ 上的值。每个 $y\in Y\cap C_0(S)$ 在 $Y$ 中选取代表 $[a,f]$，则 $f\in Y\cap C_0(Q)$。取 $l(v)=f$，上方标签 $(\chi(v),a)$ 所表示的正是 $y=\chi(f)(a)$。

这里用一个传递层 $D=|J_\gamma^Q|$。$Y\cap C_0(Q)\subseteq D$，因为每个这样的元素都有一个在 $Y$ 中的出现阶段。若底层为后继 Jensen 层，则 $\rho_0$ 有一条可数共尾列，与有界性冲突。$D$ 计算的 $\gamma$ 以下基数是正确的。确实，给定 $\xi<\gamma$，取 $\delta\in Y\cap r$ 大于 $\xi$，并在 $Y$ 中取 $C_0(Q)$ 计算的 $\delta$ 的基数 $b$ 及双射 $b\to\delta$。若 $b<\xi$，这个双射在 $D$ 内足以见证 $\xi$ 不是基数。若 $b=\xi$ 则 $\xi$ 是基数。若 $b>\xi$，任一见证 $\xi$ 不是基数的双射都可在 $J_b$ 中取得，用的是可接受性。反方向由传递性直接得出。

因此可在表中标出值属于 $D$ 且是 $D$ 中基数的标签。上方每个所选代表的值都在 $\chi(D)$ 中，因为 $f\in D$ 而 $D$ 传递。上方真基数在 $\chi(D)$ 中仍是基数，故一定有标记。下方有标记就是真基数。非基数有一个实际双射作见证，由保持有界式的图连同双射一并送过去即可。

形成有界式部分时，可以只储存等号、隶属的正反两面和一组有限基本 rud 运算的图，连同对各个自然语言谓词取迹的运算与语言常数。任一有界公式的真值集合可由这些运算给出。具体地把每个自由变量放入单点域，原子式用关系的迹，布尔运算用交差，有界存在用投影，最后检查该元组是否属于所得集合。源结构对这些运算封闭，要求它们在标签解释下交换，就保证了所有有界式的双向保真。这样避免了假定某一层内有该层自己的统一真谓词。全部基本运算在合法标签值上的比较和 §5 的低值查询都可在 $C_0(Q)$ 中形成，再按 §3 编为 $R\in L$。若为第三型，在 $J_\gamma$ 内的名字上加[自然长度篇式 (2)](MS_TYPE3_SHIFT.md) 的比较。

## 5　同步两张图，再反射整个反例

取 $\kappa<d_0<d<\lambda$，两者都大于 $\sup(Y\cap\lambda)$。每个 $\xi\in Y\cap\Lambda$ 在 $Y$ 中都有某个 $u<\lambda$ 使 $\xi<\pi(u)$，于是 $\sup(Y\cap\Lambda)\le\pi(d_0)<\pi(d)$。取 $e\in L$ 为 $\kappa\to d$ 的满射。表中加入
$$
 B(z,u)\quad\Longleftrightarrow\quad
 z\text{ 合法且其值等于 }e(u),\quad u<\kappa .
$$
第零次直接比较。正次数时可在选择 §2 的理论时额外带上 $e$。先用原参数得到 §3 的 $\eta$ 与 $h_\eta$，再取关于 $(p,e)$ 的同界理论，只用额外的参数查询等式。原有的表不需重选。上方 $B$ 的解释用 $\pi(e)=\chi(e)$。

写 $(A,B_0,\delta)$ 为可数起始模型对和交换界，$U$ 是其上的可数坏树。先有一份这样的反例，带两张进入 $W,S$ 的初等图，在共同的 $(\delta^+)^{B_0}$ 以下序数上相同，送 $\delta$ 到 $\zeta$，且第二张图的像在 $Y$ 中逐点取值。例如按 MS 第 599 页取 $Y$ 的逆坍塌在两分量上的限制。也可从一个已知的真实可数反例及其两张图出发，取 $Y$ 包含它们。此时像集可数，故逐点包含于 $Y$。

在最初 $\pi:N_j\to H_{\Theta_0}$ 的目标结构中说下面这句话。反射高度预先取到足够容纳 $W$、相应满足关系及下述集合。

> 存在一个遗传可数的起始模型对、交换界和可数坏树，第二分量为指定类型与次数。存在 $\theta:A\to W$ 初等且 $\theta(\delta)=\zeta$，以及把 $C_0(B_0)$ 中各元素送到 $\pi(R)$ 合法标签的函数 $s$。所有要求的有界真例或基本运算图都被标记，正次数时每个真 $T_n$ 三元组被标记，第零次时每个真基数被标记。对每个 $\xi<(\delta^+)^{B_0}$，存在 $u<\zeta$ 使 $\pi(B)(s(\xi),u)$ 且 $\theta(\xi)=\pi(e)(u)$。

第三型时再要求表示第二分量自然长度的一份名字通过[额外的测度比较](MS_TYPE3_SHIFT.md)。这可排除复制图将自然长度送得过高的情形。

在这句话中，$\pi(R),\pi(B),\pi(e)$ 只是三个集合参数，可把最后两项并入同一编码。句子中没有 $\pi$ 本身，也没有 $Q,S,Y,\eta$ 或标签解释函数。所取次数、语言和树的约定都用固定的自然数表示。句子在上方为真，因为可取原来的第一张图，给第二张图的每个值选一个 §3 或 §4 的标签。需要同步的共同值在 $Y\cap\Lambda$ 中，故小于 $\pi(d)$。

由初等性，$N_j$ 中存在相应见证，改用 $W_j,\kappa,R,B,e$。此处取得的是**另一份**可数反例，接下来沿用同名。其遗传可数部分被 $\pi$ 逐点固定。证明是取 $N_j$ 内由 $\omega$ 枚举传递闭包的函数，像函数仍为满射，再按秩归纳。因此把“这一份可数树在这一份可数模型对上是坏树”送回目标结构时，树和起始模型本身都不变。对无共尾良基分支的说法，目标结构包含这些可数对象的所有分支和下降列，对坏性的判断正确。此处无需让 $N_j$ 包含所有实数。涉及 $W_j$ 的第一张图一般不被 $\pi$ 固定，其初等性用集合结构满足关系的绝对性。

在背景中定义 $\varphi(x)$ 为 $s(x)$ 的下方实际值。由真例标记，$\varphi$ 保持有界式，正次数时还满足 (1.3) 的正向保持，第零次按 §4 保持基数。低值查询给出
$$
 \theta:A\longrightarrow W_j,\qquad
 \varphi:C_0(B_0)\longrightarrow C_0(Q),\qquad
 \theta\!\upharpoonright(\delta^+)^{B_0}
 =\varphi\!\upharpoonright(\delta^+)^{B_0},\qquad
 \varphi(\delta)=\kappa.
 \tag{5.1}
$$
这就给出开头声称的两张图。没有对 $\pi$ 的导出扩张子使用可数完备性。

## 6　用于 Claim 2.1.1 的顺序

1. **第一次取得可数坏树。** 若“坏”已经由真实的可数反例见证，§5 直接适用。一般情形，[MSS 第 36 页](https://arxiv.org/pdf/math/9702207#page=36) 与 MS 第 599 页用 Steel 的分支绝对性。在本题高度为正则 $\Omega$ 的第一根上，[分支篇 §§2–5](MS_BRANCH_ABSOLUTENESS.md) 给出长度小于 $\Omega$ 时的候选归约。在 §5 的反射句中加上“凡在极限后继续的真截断，其共尾良基分支唯一”。这一条也只涉及遗传可数对象。§5 中逐点固定的论证只用于第二次反射。
2. **从两张图复制树。** (5.1) 给出了 [MSS 第 38 页](https://arxiv.org/pdf/math/9702207#page=38) 实际使用的低序数同步，第二张图的高阶条件改为保持基数的 lifting。按 [Jensen–Steel，Definitions 4.5、§5 的 (2) 与 (3)](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=30)，第二根的次数上界为 $n$，两根的交换参数和一致界均为 $\delta$。单根上给定作用段的传播见[次数移位](MS_DEGREE_SHIFT.md)和[无下降极限](MS_DEGREE_LIMIT.md)。[两根复制篇](MS_TWO_ROOTS.md) 展开了跨回第一根的移位和长度取到交换界的特例。对第三型，仍使用单根复制给出的支撑图。这里不把 lifting 加强为双向 $r\Sigma_{n+1}$ 初等。

在上述单树范围内，按 (5.1) 拉回下方策略就与可数反例矛盾。故由下方 $(W_j,Q_j,\kappa_j)$ 可迭代得式 (1.2) 不可能。全段只处理有界时如何回拉可数反例，不负责共尾后恢复 $Q^*$，也不包含任意多备用模型同时参加的迭代。
