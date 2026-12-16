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
前两项是该次超幂的性质。最后一项可逐个对象核对。对 $A\subseteq\kappa$，由导出扩张子的单坐标测试，$b\in\chi(A)$ 当且仅当 $b\in\pi(A)$，其中 $b<\zeta$。对 $L$ 中的一般对象，用 $L$ 内的 $\kappa$ 上有根良基关系码，两个像对关系、指定点与坍塌给出相同结果。这里用的是共同低段的可接受性。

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

设 $n>0$。在 $C_0(Q)$ 中固定一个参数组 $p$，包括 $\vec p_n$、有限生成式中的参数和所用的规范 Skolem 程序参数。对 $\kappa<\eta<r$ 取
$$
 t_\eta=\operatorname{Th}_{r\Sigma_n}^{Q}(\eta\cup\{p\})\in C_0(Q).
$$
存在性用投射的定义。$t_\eta$ 中的序数实参按位置编号，$p$ 单独作一个常量记号。以 $n$ 级 Skolem 项及来自 $\eta$ 的有限序数串指名对象。名字域可以很大，下一节才把它缩到 $\kappa$。

**读表规则。** 一组名字是否合法、值是否满足给定 $r\Sigma_n$ 公式，都由 $t_\eta$ 读取。将每个项的单值图与待查公式合取，存在量化项值。所得仍是同级公式。运算只改变有限语法码和实参位置。使用固定级的规范偏 Skolem 项，不能把偶然在某个结构中有唯一解的任意公式当成在所有结构上都单值的项。给定合法名字 $d_\alpha,d_q,d_t$，作以下检验。

1. 找 $\beta<\eta$ 使 $d_\alpha$ 的值为 $\beta$。
2. 检验 $d_t$ 的值只含以 $\beta$ 以下实参及一个参数位置写成的合法理论条目。
3. 对每一公式码 $m$ 和每一相应长度的 $\vec u\in\beta^{<\omega}$，比较“$(m,\vec u)$ 属于 $d_t$ 的值”和“在 $d_q$ 的值及 $\vec u$ 上第 $m$ 式为真”。两者都按上面的代入规则向 $t_\eta$ 提问，要求答案相同。

第 2 项约束所有多余条目。可将每个条目的有限句法检验和序数限制写为有界式，使用固定在低层的自然数语法表。第 3 项允许在**计算表的结构中**量化 $\eta^{<\omega}$，不要求每个名字都代表一个小于 $\kappa$ 的集合。这样恰好识别 (1.3) 中 $\alpha<\eta$ 的真例。还可从 $t_\eta$ 投影出所需的序数串域。对任意有限元数，恒真公式的条目已经带有全部相应实参。

同一次计算还解释了真值分层。对固定 $r\Sigma_{n+1}$ 图，把存在见证及其用到的 $T_n$ 证书都写成上述名字，只接受通过检验的证书。每个通过的计算都真实成立。反过来，固定一个真实计算，其有限个见证都可由 $n$-健全性写成使用 $r$ 以下有限参数的 $n$ 级名字。取 $\eta$ 越过这些参数和各个理论的序数界，就会通过。增大 $\eta$ 不改变已通过的计算。参照 [Schlutzenberg，Lemma 6.4 的证明，第 37 页](https://arxiv.org/pdf/2011.10037#page=37) 中用低一级理论分层的步骤。这里只借用分层，不要求所枚举的函数在全域上有定义。

## 3　从任意大小的名字域缩到一张低表

取该生成式给出的规范 $r\Sigma_{n+1}$ 偏满射 $h:\kappa\rightharpoonup C_0(Q)$。输入包含语法码及有限个小序数，参数用 $p$。为使两边用同一个程序，可在输入中写明使用哪一项 Skolem 运算与哪几个参数位置。若旧式参数 $u_n$ 出现，也按参数位置传递。令
$$
 h_\eta(v)=\xi\quad\Longleftrightarrow\quad
 v<\kappa,\quad \xi<\eta,\quad t_\eta\text{ 给出 }h(v)=\xi\text{ 的成功证书}.
$$
依 §2，$h_\eta\in C_0(Q)$，这些部分图按包含递增，其并枚举全部 $r$ 以下序数。设
$$
 c_\eta=\sup\{\xi+1:\xi\in\operatorname{ran}h_\eta\cap\lambda\}.
$$
总有 $c_\eta<\lambda$。若 $\lambda=r$ 则由 $\eta<r$ 即得，否则用内部后继没有以 $\kappa$ 的子集为域的无界函数。后一项的计算见[可逼近性篇 §2](MS_APPROACHABILITY.md)。$c_\eta$ 非降且共尾于 $\lambda$。由 (1.2)，可固定一个 $\eta$ 使 $c_\eta>\sup(Y\cap\lambda)$。若 $\delta\in Y\cap r$ 且 $\delta>\kappa$，因 $c_\delta\in Y\cap\lambda$，必有 $\delta<\eta$。每个 $\xi\in Y\cap r$ 都能在 $Y$ 中选取一个枚举到它的阶段，因此
$$
 Y\cap r\subseteq\operatorname{ran}h_\eta\subseteq\eta.
 \tag{3.1}
$$

**上方也只需这一份表。** 以 $\chi(p)$ 作参数在 $S$ 中作同样的计算，记上方表为 $h^\uparrow_\theta$。因 $\chi$ 保持真 $T_n$ 三元组，$\chi(t_\eta)$ 就是上方关于 $\chi(\eta),\chi(p)$ 的整份理论。§2 的计算对这份集合和有限串域全是有界的，所以
$$
 \chi(h_\delta)=h^\uparrow_{\chi(\delta)}\qquad(\kappa<\delta<r).
$$
对任意 $\xi\in Y\cap r'$，先在上方取一个枚举到它的阶段，再用 (1.1) 取更高的 $\chi(\delta)$。可在 $Y$ 中选择 $\delta$，于是 $\delta<\eta$。故
$$
 Y\cap r'\subseteq\operatorname{ran}\chi(h_\eta)\subseteq\chi(\eta).
 \tag{3.2}
$$
即便 $\eta\notin Y$，这个推理也成立。尤其，上方给出 $\xi$ 的输入仅要求小于 $\zeta$，没有理由它必须是某个 $\pi(v)$。

下方现在用标签 $(m,\vec v)$ 表示 $n$ 级第 $m$ 个项在 $h_\eta(\vec v)$ 和 $p$ 上的值，$\vec v\in\kappa^{<\omega}$。上方相应地用 $\chi(h_\eta)$ 和 $\chi(p)$。由 $n$-健全性，$Y\cap C_0(S)$ 中每个元素都有上方标签，因为所需的有限序数参数可在 $Y\cap r'$ 中选取。下方只记录以下关系。

* 标签合法，任一有界公式在合法标签组上为真。用 §2 把项代入 $t_\eta$。有界式的否定同样列入。
* 三个标签表示一个通过 §2 检验的 $T_n$ 真例，限第一项的值小于 $\eta$。
* §5 所需的低值查询。若为第三型，另加[自然长度篇式 (2)](MS_TYPE3_SHIFT.md) 的一次测度比较。

各项都由 $C_0(Q)$ 内的有界运算形成，合成一张 $\kappa$ 子集码 $R\in L$。因此 $\pi(R)=\chi(R)$。在 $\pi(R)$ 上对 $Y\cap C_0(S)$ 的标签，所有真实的 $T_n$ 三元组都被标记。这里关键是 (3.2) 确保第一个分量在检验范围内。下方读一个有标记的三元组，也必得到真的 $T_n$ 三元组。**从未用无标记推出全结构中为假。**

## 4　第零次的基数表

此时在 $C_0(Q)$ 直接使用[回拉篇引理 2.1](MS_PULLBACK.md) 的 $h_p$，以下改记为 $l$，避免和 §2 的固定参数混淆。由 (1.2) 有 $Y\cap C_0(Q)\subseteq\operatorname{ran}l$。特别地
$$
 \gamma=\sup(Y\cap r)<r,
$$
因为值域是结构内的集合，它所含的序数有界。以 $(v,a)$ 表示实际函数 $l(v)$ 在 $a\in[\kappa]^{<\omega}$ 上的值。每个 $y\in Y\cap C_0(S)$ 在 $Y$ 中选取代表 $[a,f]$，则 $f\in Y\cap C_0(Q)$。取 $l(v)=f$，上方标签 $(\chi(v),a)$ 所表示的正是 $y=\chi(f)(a)$。

这里用一个传递层 $D=|J_\gamma^Q|$。$Y\cap C_0(Q)\subseteq D$，因为每个这样的元素都有一个在 $Y$ 中的出现阶段。若底层为后继 Jensen 层，则 $\rho_0$ 有一条可数共尾列，与有界性冲突。$D$ 计算的 $\gamma$ 以下基数是正确的。确实，给定 $\xi<\gamma$，取 $\delta\in Y\cap r$ 大于 $\xi$，并在 $Y$ 中取 $C_0(Q)$ 计算的 $\delta$ 的基数 $b$ 及双射 $b\to\delta$。若 $b<\xi$，这个双射在 $D$ 内足以见证 $\xi$ 不是基数。若 $b=\xi$ 则 $\xi$ 是基数。若 $b>\xi$，任一见证 $\xi$ 不是基数的双射都可在 $J_b$ 中取得，用的是可接受性。反方向由传递性直接得出。

因此可在表中标出值属于 $D$ 且是 $D$ 中基数的标签。上方每个所选代表的值都在 $\chi(D)$ 中，因为 $f\in D$ 而 $D$ 传递。上方真基数在 $\chi(D)$ 中仍是基数，故一定有标记。下方有标记就是真基数。非基数有一个实际双射作见证，由保持有界式的图连同双射一并送过去即可。

形成有界式部分时，可以只储存等号、隶属的正反两面和一组有限基本 rud 运算的图，连同对各个自然语言谓词取迹的运算与语言常数。任一有界公式的真值集合可由这些运算给出。具体地把每个自由变量放入单点域，原子式用关系的迹，布尔运算用交差，有界存在用投影，最后检查该元组是否属于所得集合。源结构对这些运算封闭，要求它们在标签解释下交换，就保证了所有有界式的双向保真。这样避免了假定某一层内有该层自己的统一真谓词。全部基本运算在合法标签值上的比较和 §5 的低值查询都可在 $C_0(Q)$ 中形成，再按 §3 编为 $R\in L$。若为第三型，在 $J_\gamma$ 内的名字上加[自然长度篇式 (2)](MS_TYPE3_SHIFT.md) 的比较。

## 5　同步两张图，再反射整个反例

取 $\kappa<d<\lambda$ 大于 $\sup(Y\cap\lambda)$，则 $\pi(d)>\sup(Y\cap\Lambda)$。取 $e\in L$ 为 $\kappa\to d$ 的满射。表中加入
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
2. **从两张图复制树。** (5.1) 给出了 [MSS 第 38 页](https://arxiv.org/pdf/math/9702207#page=38) 实际使用的低序数同步，第二张图的高阶条件改为保持基数的 lifting。按 [Jensen–Steel，Definitions 4.5、§5 的 (2) 与 (3)](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=30)，第二根的次数上界为 $n$，两根的交换参数和一致界均为 $\delta$。单根上的传播可用上引 Remark 2.3。[两根复制篇](MS_TWO_ROOTS.md) 展开了跨回第一根的移位和长度取到交换界的特例。对第三型，仍使用单根复制给出的支撑图。这里不把 lifting 加强为双向 $r\Sigma_{n+1}$ 初等。

在上述单树范围内，按 (5.1) 拉回下方策略就与可数反例矛盾。故由下方 $(W_j,Q_j,\kappa_j)$ 可迭代得式 (1.2) 不可能。全段只处理有界时如何回拉可数反例，不负责共尾后恢复 $Q^*$，也不包含任意多备用模型同时参加的迭代。
