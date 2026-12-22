# 弱可顺从的迭代为什么保持最早缺失理论

这是[集合型直接比较](MS_DIRECT_COMPARISON.md)和[首次分歧](MS_FIRST_FORK.md)所用的有限次数计算。比较 [Schlutzenberg，Lemma 2.21](https://arxiv.org/pdf/1412.0085#page=16) 及[另一文的 Definition 3.3、Fact 3.7](https://arxiv.org/pdf/2011.10037#page=22)。下面把原证明中「小理论的像准确」与「像多出条目」两个情形合并。只对实际取用的短扩张子假设弱可顺从性，不假定每个多根系统都具有贴近性。

取 $m$-健全前鼠 $P$，$C=C_0(P)$，$r=\rho_m(P)$。在 $d=\operatorname{crit}E<r$ 作第 $m$ 次超幂，设其良基并按相应前鼠解释，写 $j:C\to U$。用[次数超幂篇](MS_DEGREE_ULTRAPOWER.md)的 $r\Sigma_{m+1}$ 双向初等性、$\rho_m(U)=\sup j[r]$ 和低阶参数像。记
$$
 T_\alpha(q)=\operatorname{Th}_{r\Sigma_{m+1}}^P
                  (\alpha\cup\{q,\vec p_m\}),\qquad
 T'_\beta(j(q))=\operatorname{Th}_{r\Sigma_{m+1}}^U
                  (\beta\cup\{j(q),j(\vec p_m)\}).
$$
公式条目只存序数串及参数位置，不存 $q$ 这个对象。可再带任一固定参数 $x$，目标带 $j(x)$。不致混淆时省略参数。

## 1　像中的真例构成一个初段

固定 $\omega\le\alpha<r$，且 $T_\alpha\in C$。给每个真条目按[见证篇式 (1)](MS_SOLIDITY_CUT.md)比较首次成功的站。这里实参都低于 $r$，所以正次数时一律使用同一份 $t_\eta(q,\vec p_m)$，要求实参小于 $\eta$。第零次用微层中已有整份成功包的检验。写
$$
 B_\eta=\{e\in T_\alpha:e\text{ 到 }\eta\text{ 站已经成功}\},\qquad
 e\prec f\iff\exists\eta\ (e\in B_\eta\land f\notin B_\eta).
$$
$B_\eta$ 递增，覆盖全部 $T_\alpha$。在 $T_\alpha$ 上，$\prec$ 是按首次成功严格比较的预良序。它本身属于 $C$。事实上，「有一站使前者已成功而后者未成功」是统一的 $r\Sigma_{m+1}$ 问题，其公式号与两个实参串的合并都可从原条目计算，答案已记录在 $T_\alpha$ 中。不必在 $C$ 中收集所有的 $B_\eta$。

有
$$
 T'_{j(\alpha)}\subseteq j(T_\alpha),\qquad
 e\in T'_{j(\alpha)},\ f\in j(T_\alpha)\setminus T'_{j(\alpha)}
      \ \Longrightarrow\ e\ j(\prec)\ f .
 \tag{1.1}
$$
第一项若失败，某个固定问题在一组目标实参上成功但该条目不属于像表。这是一个第 $m+1$ 级存在式，可反射。第二项若失败，取见证 $e$ 成功的一站，在该站 $f$ 尚未成功。存在这样一对条目和一站且像关系中没有这条边，同样可反射。故真例在像表中为向下封闭的初段，同一首次成功站的条目不会被切开。此处不用 $j(\prec)$ 在外部良基。

## 2　小理论作为集合仍然存在

证明
$$
 \alpha<r,\quad T_\alpha\in C\quad\Longrightarrow\quad
 T'_{j(\alpha)}\in U .
 \tag{2.1}
$$
若 (1.1) 的包含为等号，已经完成。否则取一个多余条目 $y=[a,f]$。可令 $f:[d]^{|a|}\to T_\alpha$ **属于** $C$。第零次直接限制实际函数，正次数将 $f$ 在落入 $T_\alpha$ 的正集上保留，别处改为一个固定真条目。它的图只涉及公式号、$d$ 和 $\alpha$ 的有限串，故由 $\max(d,\alpha)<r$ 得出成员关系。这里未把任意高值代表当作集合。

给每个 $e\in T_\alpha$，$j(e)$ 为真，故 $j(e)\ j(\prec)\ y$。于是 $f$ 的值对 $\prec$ 严格共尾。用 $C$ 中的一份编号把它列为 $\langle e_\xi:\xi<d\rangle$，无需单调。定义
$$
 b(e)=\min\{\xi<d:e\prec e_\xi\}.
$$
这是 $C$ 中的有界计算。下面证明
$$
 T'_{j(\alpha)}=\{z\in j(T_\alpha): j(b)(z)<d\}.
 \tag{2.2}
$$

先看站的界。正次数取 $\eta>\max(d,\alpha)$，第零次只须使用足够晚的微层。源端的 $B_\eta$ 在给定的低理论或微层上有界地算出，故 $j(B_\eta)$ 是目标端截至 $j(\eta)$ 的实际成功表。这里对**所有** $j(\alpha)$ 以下的新串应用[理论表篇式 (5)](MS_THEORY_TABLES.md)，第零次用相对化到给定微层后的包检验。由于 $j[r]$ 在目标站序中共尾，
$$
 T'_{j(\alpha)}=\bigcup_{\eta}j(B_\eta).
 \tag{2.3}
$$
各 $B_\eta$ 都是 $T_\alpha$ 的真初段，否则由 (2.3) 不会有多余条目。给定 $z\in j(B_\eta)$，取 $c\in T_\alpha\setminus B_\eta$。在源端所有 $B_\eta$ 的条目均早于 $c$，故 $z\ j(\prec)\ j(c)$。$b$ 非降，因而 $j(b)(z)\le j(b(c))=b(c)<d$。反向，若 $j(b)(z)=\xi<d$，则 $z\ j(\prec)\ j(e_\xi)$。后者为真，由 (1.1) 前者也真。这证明 (2.2)。

这一步只对短行使用 $j\restriction d=\mathrm{id}$，未用弱可顺从性。对比[见证篇 §3](MS_SOLIDITY_CUT.md)，那里给定带序数的见证，允许高参数超过 $r$。这里从一张已在载体内的低理论本身出发，靠多余条目的代表构造序数界。

## 3　移动的缺失理论不能成为集合

设 $\omega\le\zeta<r$ 为极限序数，$T_\zeta\notin C$，但对 $\omega\le\alpha<\zeta$ 均有 $T_\alpha\in C$。令 $\zeta'=\sup j[\zeta]$。要证
$$
                       T'_{\zeta'}\notin U .
 \tag{3.1}
$$
这一步要求 $E$ 对 $P$ 弱可顺从。把需要的形式写明。给 $C$ 中的一张关系 $A\subseteq D\times [d]^h$，其中 $D$ 是有限个 $d$ 坐标的集合，固定 $h$ 元支撑 $a$，则
$$
 \{x\in D:A_x\in E_a\}\in C .
 \tag{3.2}
$$
在普通超幂中，这是 $A$ 的像在该支撑处、限制到旧坐标的截面。由弱可顺从性不增加 $d$ 子集，按低配对编码送回即可。反过来，对高次数代表 $[a,f]\subseteq d$，在 $C$ 中形成 $v\in f(u)$ 的低表，(3.2) 即给出这个子集本身。故有限次数的低子集也不增加。

若 $\zeta\le d$，则两份理论条目相同，(3.2) 即证。下设 $d<\zeta$，反设 $T'_{\zeta'}=[a,f]\in U$，写 $D=[d]^{|a|}$。只用关系
$$
 F(u,e)\iff e\text{ 是 }\zeta\text{ 以下的合法条目，且 }e\in f(u).
$$
它在 $C$ 中。正次数用 $d,\zeta<r$ 和本级有限串检验。第零次在 $\bigcup\operatorname{ran}f$ 上截取即可。记 $F_\alpha(u)$ 为其中实参都小于 $\alpha$ 的条目。$j(\alpha)<\zeta'$，所以这一行族在 $a$ 处的商值正是 $T'_{j(\alpha)}$。这是先按各实参限制、再取商的有界等式。

**单行回读。** 对每个 $\omega\le\alpha<\zeta$，由 (1.1) 和有界 Łoś，存在 $X_\alpha\in E_a$，使 $u\in X_\alpha$ 时 $F_\alpha(u)$ 都是 $T_\alpha$ 关于本节先后关系的向下封闭初段。尤其它们按包含可比。无需同时选择全部 $X_\alpha$。令
$$
 R_\alpha(u,v)\iff F_\alpha(u)\subseteq F_\alpha(v),\qquad
 S_\alpha=\{u:\{v:R_\alpha(u,v)\}\in E_a\}.
$$
则
$$
 T_\alpha=\bigcup_{u\in S_\alpha}F_\alpha(u).
 \tag{3.3}
$$
若 $u\in S_\alpha$，取 $v\in X_\alpha$ 使 $R_\alpha(u,v)$，就有 $F_\alpha(u)\subseteq F_\alpha(v)\subseteq T_\alpha$。反向固定 $e\in T_\alpha$。因 $j(e)$ 为真，$Y=\{u\in X_\alpha:e\in F_\alpha(u)\}\in E_a$。若某个 $u\in Y$ 给出真初段，取遗漏的 $c\in T_\alpha$。测度一的 $v\in X_\alpha$ 含 $c$，初段可比迫使 $F_\alpha(u)\subseteq F_\alpha(v)$，所以 $u\in S_\alpha$。若 $Y$ 上全都是整表，则 $Y$ 中任一 $u$ 都可用。由此得到 (3.3)。这同时处理了像表恰为真理论的情况。

**合并行。** 只知每个 $S_\alpha\in C$ 还不足以取并。$R_\alpha$ 随 $\alpha$ 递减。对每个 $(u,v)\in D^2$，若有失败，记第一次失败的 $\alpha$ 为 $p(u,v)$。整张部分图 $p$ 由 $F$ 在 $D^2\times\zeta$ 上有界分离得到。

* 若 $\operatorname{ran}p$ 有界，在一个界以后 $R_\alpha$ 都相同。取一份共同的 $S$，由 (3.2) 它在 $C$ 中。由 (3.3) 在 $\zeta$ 以下取并，得到 $T_\zeta=\bigcup_{u\in S}F(u)$，这里 $F(u)$ 指完整一行。
* 若 $\operatorname{ran}p$ 无界，只取这些行号。对 $(u,v,w)$ 同时用 (3.2)，测量变元 $z$ 满足 $R_{p(u,v)}(w,z)$ 的集合。这样一次得到所有 $w\in S_{p(u,v)}$ 的关系，输入仍为固定有限个 $d$ 坐标。按 (3.3) 的有界并恢复 $T_\zeta$。

两种情形都在 $C$ 的既有集合上形成 $T_\zeta$，矛盾。无需在 $C$ 内判定 $\zeta$ 的共尾度。

## 4　从一张理论到最小对

记 $(z,\zeta)$ 为[见证篇 §4](MS_SOLIDITY_CUT.md)所述最小对。先有 $(z,\zeta)\le(\varnothing,r)$。$m>0$ 时在 $r$ 处已有用 $\vec p_m$ 生成全体的偏枚举，按对角化真理论必缺失。$m=0$ 时全高度的序数实参不能由集合中的一张理论容纳。故 $z$ 非空时 $\max z<r$。$\zeta$ 必为极限，否则把末界 $\xi+1$ 换成参数 $\xi$ 和末界 $\xi$，可由较早理论读出原理论。这里用允许最后两项相等。

一方面，若 $\zeta=r$，则 $z=\varnothing$，由 $\rho_m(U)=\sup j[r]$ 在目标重复对角化。否则由 (3.1) 知 $(j(z),\zeta')$ 处的理论缺失。另一方面，任何比它早的候选，若在 $j(z)$ 的某一位变小或恰在该位结束，用源中该位关于更高参数的理论及 (2.1)，再作限制和代入即可。若已读完 $j(z)$，则首个更小的坐标低于某个 $j(\alpha)$，$\alpha<\zeta$。再用 (2.1) 降低界。于是
$$
 z_{m+1}^{U}=j(z),\qquad \zeta_{m+1}^{U}=\sup j[\zeta].
 \tag{4.1}
$$

## 5　极限并不要求末界来自某一站

在一条实际无下降的良基尾段上按分支次序归纳。对极限图 $j_{0\lambda}$，候选为 $(j_{0\lambda}(z_0),\sup j_{0\lambda}[\zeta_0])$。更早的候选只有有限多个参数和一个末界，可在同一站取到。若在高参数处较小，直接在该站比较。若在末界处较小（含先添一个更小的高位），先取一个严格更大的 $j_{0\lambda}(\xi)$，$\xi<\zeta_0$，也并到该站。故该站中的候选更早，理论存在。

为将这份**已存在**的小理论传到极限，逐站用 (2.1)。在极限处若所有较早的理论都恰是原理论的像，任一条目的实参在某共同站出现，由[极限真值](MS_DEGREE_LIMIT.md)即得等号。若有第一次多出条目的站，它不能是极限。设第一次偏差出现在从 $s$ 到 $s+1$ 的后继步，在 $s$ 站取 §2 中的序列 $\langle e_\xi:\xi<d\rangle$。此时 $s$ 站的理论仍为集合。

取最小的 $\delta\le d$ 使前 $\delta$ 项对该站的先后关系严格共尾。它是非零极限。§2 的首个超越函数 $b$ 的值都小于 $\delta$。写 $h=j_{s\lambda}$，$A$ 为 $s$ 站的这张理论。则末端所求理论为
$$
              \{e\in h(A):h(b)(e)<\sup h[\delta]\}.
$$
任一真条目在某个像站 $h(\eta)$ 已成功。由 (2.3) 的同一计算，$s$ 站有真条目 $c$ 严格晚于 $\eta$，所以 $h(b)(e)\le h(b(c))<\sup h[\delta]$。反之若满足截取不等式，取 $\xi<\delta$ 使 $h(b)(e)<h(\xi)$。前 $\xi$ 项在源端由某个真条目 $c$ 界住。送出该有界关系得 $e$ 严格早于 $h(c)$，于是 $e$ 真。所用截点至多 $h(\delta)$，可在末模型作分离。这里用到的只是极限图在站序上的共尾性，来自[无下降极限 §1](MS_DEGREE_LIMIT.md)。具体地，每个后站的站界都低于更早站某个站界的像，由后继共尾性和极限表示归纳。这就排除了更早的缺失。

最后，若候选理论在极限为集合，则其末界也为集合，因为恒真条目给出全部序数实参。将理论和末界一起拉回某站 $t$。末界的原像恰为 $\zeta_t$。若更小，取某个 $\xi<\zeta_0$ 使 $j_{0t}(\xi)$ 更大，向上矛盾。若更大，则 $\zeta_t$ 是内部对象，$j_{t\lambda}(\zeta_t)$ 是早期逐点像的上界，却严格低于所称末界，同样矛盾。逐式在站 $t$ 的每个有限元组上核对，原像就是本应缺失的理论。由此完成极限归纳。
