# 两种行的插值和极限为何给同一类图

这里补[宽度一篇 §3](MS_WIDTH_ONE.md)在比较首选参数以前的步骤。对照 [SZ 3.7–8 和 3.10–11](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=69)。在本题的普通零次行上，选图时保留保基数这一条。这样可直接使用 Zeman 9.3.2 的原陈述。以下证明这批图确实够用。

固定 $\tau\in\operatorname{acc}T$，$\operatorname{cf}^W\tau>\omega$。以下一律在 $W$ 中取集、取壳及取直极限。令 $U$ 是 $\tau$ 处的已选结构，参数为 $p$。普通型用 $m=n_\tau$、$U=N_\tau$。原鼠型用 $m=0$、$U=M_\tau$，包括全顶行的约定。两者都有
$$
 r_{m+1}(U)=\kappa<r_m(U),\qquad
 U=h_U^{m+1}(\kappa\cup\{p\}),\qquad \tau=(\kappa^+)^U .
$$
原鼠型的计算由[公式换算篇 §5](MS_PROTO_FORMULAS.md)给出。

令 $D$ 为放宽选择得到的行号集。普通型用 $N_\sigma$、同次数和同类型，允许该位置另有强除子。原鼠型只要求沿用目标临界点及对应参数长度的强除子可用，取这份原鼠，未要求它在 $\sigma$ 处被首选。两种都要求有[宽度一篇 §1](MS_WIDTH_ONE.md)的图和广义见证。以下用 $\sigma$ 表示较低行号。

## 1　无界性

给 $\alpha<\tau$，在足够高的 $H_\chi^W$ 内取含 $\alpha,\tau,T,U,p$ 和上述数据的可数初等壳 $Y$。置 $\sigma=\sup(Y\cap\tau)$。则 $\alpha<\sigma<\tau$，且 $Y\cap T\cap\tau$ 共尾于 $\sigma$，故 $\sigma\in T$。写 $a:U_0\to U$ 为逆坍塌在相应结构上的限制。把 $a$ 在 $J_{\tau_0}$ 的限制按 [SZ 1.2](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=15) 插值，
$$
 U_0\xrightarrow{u}V\xrightarrow{e}U,\qquad
 eu=a,\quad u(\kappa_0,\tau_0)=(\kappa,\sigma),\quad
 e\restriction\sigma=\mathrm{id},\quad e(\sigma)=\tau .
$$
这里 $u$ 是伪超幂图，在第 $m$ 型共尾。$e$ 保持第 $m$ 型有界公式。令 $p'=u(p_0)$。

**结构。** 原鼠型的 $u$ 是共尾粗图，相干性按 [SZ 第 13 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=13) 的 $Q$ 句保持。普通型若被动，直接使用被动结构。若活动，本题为 A 型，且普通型在 $m=0$ 时顶行临界点不小于 $\kappa_0$，否则是 pluripotent 行，已进入另一类。故对临界点后继以下的全部测度输入，粗图把需要的低段共尾地送到像段。具体地，从 $\kappa_0$ 出发的每个集合函数在顶行临界点的后继基数中取值时都有界。给一个像侧的低集合，用其代表的值所在的共同有界层，即有一层旧输入将它包住。旧层的顶行取值图可用临界点长的低枚举取得，参见[小商计算](MS_ACTIVE_CORE.md)。于是顶行仍为全行。同样对更高的临界点像取界，$u$ 在该像处连续。由 SZ 1.5(c) 保持前鼠类型。$m>0$ 用较低型的二级保持及 SZ 1.5(a)。

**保基数。** 普通型 $m=0$ 时 $u$ 在整个载体共尾，$a$ 对 $U_0$ 上的公式完全初等。若 $\gamma$ 是 $V$ 的基数，用 $u$ 的共尾性及源中的满射取得一个源基数 $\xi$ 使 $\gamma\le u(\xi)$。$e(u(\xi))=a(\xi)$ 是真目标基数。等号直接完成，严格不等号时，将基数判定限制到 $J_{u(\xi)}$，沿 $e$ 送到 $J_{a(\xi)}$，用可接受性返回全目标。见[原鼠凝聚篇式 (6)](MS_PROTO_CONDENSATION.md)的相同论证。普通正次数自动有普通一级保真。

**生成与参数。** 每个 $x\in V$ 由源的好函数和有限个 $\kappa$ 以下支撑给出。先在 $U_0$ 用 $p_0$ 和低输入算出这张函数所需的有限参数，将这些成功计算沿 $u$ 送出，再代入支撑。复合后得到
$$
 V=h_V^{m+1}(\kappa\cup\{p'\}).
 \tag{1}
$$
$\kappa$ 属于相应型域，故 $r_m(V)>\kappa$。对式 (1) 的枚举对角化得 $r_{m+1}(V)\le\kappa$。$J_\sigma$ 已与目标一致，$\kappa$ 以下各序数的子集都已齐全，所以取等号，最终投射也是 $\kappa$。对 $p'$ 每个坐标，沿 $u$ 送出 $U_0$ 中的标准见证即得广义见证。其 $e$ 像恰为 $U$ 中原来选入壳的见证，因为 $eu=a$。由 [SZ 第 9–10 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=9) 的参数判据得 $p'=p_V$，并得健全性和坚实性。此处没有先认定 $V$ 可迭代。

普通型按[局部凝聚篇 §3](MS_LOCAL_SQUARE.md)得到 $V=N_\sigma$。原鼠型用[原鼠凝聚](MS_PROTO_CONDENSATION.md)认出 $V$，再用[低函数篇 §4](MS_DOMAIN_CLOSURE.md)取得强性。于是 $\sigma\in D$。

## 2　闭性

令 $\sigma<\tau$ 为 $D$ 的积点，故 $\sigma\in T$。按[宽度一篇 §2](MS_WIDTH_ONE.md)的因子图取 $D\cap\sigma$ 上的直极限 $V$。写 $u_i:U_i\to V$，并定义 $e(u_i(x))=e_i(x)$，其中 $e_i:U_i\to U$ 是原图。相容性保证定义良好，$e$ 把隶属关系送入真实目标，所以 $V$ 良基。对每个 $z<\sigma$ 在 $i>z$ 处读出该点，知 $e$ 固定 $\sigma$ 以下，而各行号 $i$ 给出同一个直极限元素，恰为 $\sigma$，其像为 $\tau$。每个 $\kappa$ 与 $\sigma$ 之间的序数都能在更晚一站取得从 $\kappa$ 出发的满射，而 $\sigma$ 的坍缩将使 $\tau$ 也坍缩。因此 $\sigma=(\kappa^+)^V$。

用 [SZ 第 10–11 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=10) 的分型直极限定理。各站带相应的非常好参数且图保参数，故第 $m$ 型域由各站相应域取并得到。$e$ 在该型保持有界真值。普通零次时，若 $\gamma=u_i(x)$ 为基数，$x$ 在源中也为基数，否则送出一张满射便矛盾。由选图要求 $e(\gamma)=e_i(x)$ 在目标仍是基数。正是为这一步，在普通零次行上一直保留该条件。

相干性及普通行的全测度要求由直极限的尾部保持性质得到。对一个给定输入，到一站取它的代表，该站的顶行值提供极限中的正例。普通 A 型还要求无完整切点。对任何一个候选切点，取它的一站代表，该站在此处违反完整性的低函数及支撑随图送出。于是仍为 A 型。关于真初段的要求在相应集合段上相对化。

参数的直极限记为 $p'$。给 $x=u_i(y)$，将源中用 $\kappa$ 以下输入及 $p_i$ 算出 $y$ 的成功计算送出，即得式 (1)。如前，投射为 $\kappa$。目标的每个所需广义见证已在某个 $e_i$ 的像中，故在 $e$ 的像中。用广义见证条件的向下保持，得到 $V$ 中的广义见证。由同一参数判据及两类凝聚认出 $V$。原鼠型还用[低函数篇 §5](MS_DOMAIN_CLOSURE.md)逐个输入验证强性。因此 $\sigma\in D$。

最后按[选取篇 §§3–5](MS_DIVISOR_TAIL.md)去掉一个有界初段，在剩下的 $D$ 上各站沿用的选择已经是它们自己的首选。这给出[宽度一篇 §3](MS_WIDTH_ONE.md)需要的闭无界尾部。
