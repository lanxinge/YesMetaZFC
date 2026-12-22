# 在真正的后继处结束弱覆盖反证

这里选用[厚集传输篇 §2](MS_THICK_TRANSFER.md)的 $W$。只用于[局部弱覆盖式 (2.2)](MS_LOCAL_COVERING.md) 的位置，故 $\kappa$ 是背景极限基数，$\lambda=(\kappa^+)^W=\Lambda_{\beta_*}<\tau$。已经有 $S=S_{\beta_*}$，与 $W$ 共享 $J_\lambda$，$S$ 中 $\lambda$ 是 $\kappa$ 的后继或恰为初始高度。$(W,S,\kappa)$ 可迭代。关于这些输入，见[两壳的次序](MS_ORDER.md)、[MSS §§2.5–2.6、3.4–3.7](https://arxiv.org/pdf/math/9702207#page=25)。

这一个位置有两处简化。集合型只需比较 $\lambda$ 两侧的投射。高度型从两张来源图相等直接得到一族低迹，只回拉一个有限参数。

## 1　共同后继把下降和不下降分开

比较 $W$ 与 $(W,S,\kappa)$，记末模型为 $B,D$。比较在 $\Omega$ 以前停止，见[稳定高度篇](MS_STABLE_HEIGHT.md)。当 $S$ 高 $\Omega$ 时，它的稳定性和最大基数共尾度先由 §2 的来源图取得。两边每次分歧的行号至少为 $\lambda$，$J_\lambda$ 保留，$\lambda$ 一旦在模型内部便仍为基数。长度等于 $\lambda$ 的行只能来自初始顶端。长度严格超过 $\lambda$ 时，若其被动载体中有坍缩 $\lambda$ 的图，图的遗传大小至多为 $\kappa$，会违反此前的基数性质。相应超幂中该行号为基数，与载体一致到此行号，故也不会坍缩 $\lambda$。

任何真正下降的临界点都至少为 $\lambda$。低于 $\kappa$ 的边在系统侧直接回备用 $W$，测全其临界点子集。两边任何等于 $\kappa$ 的边也测全前驱的 $\kappa$ 子集，且各站的所用次数投射都严格高于 $\kappa$。起点用次数的选择，以后用所用行号和无下降区间的次数界。$(\kappa,\lambda)$ 中没有基数。若有高度恰为 $\lambda$ 的起始根，真截断它也只能在临界点低于 $\lambda$ 时发生，已由全域性排除。

按[直接比较篇 §§2–3](MS_DIRECT_COMPARISON.md)用首个缺失理论的 $(z,\zeta)$ 判别。此处各边在实际作用段的临界点上保持子集，包括第一次回到备用根，因为两边都已有共同 $J_\lambda$。没有在供体比作用段多测子集的情形使用该判别。

| 末分支来源 | 能否为对方真初段 | 在共同末模型中如何辨认 |
|---|---|---|
| 从 $W$ 或完整的 $S$ 无下降 | 高 $\Omega$，不能 | 全部有限次数健全 |
| 最后一次下降 | 非平凡的 $m$ 次图，下一次不健全，不能 | $\zeta_{m+1}\ge\lambda$ |
| 从集合型 $S$ 无下降 | 在下一层坍缩 $\lambda$，不能 | 取 $n=n(S,\kappa)$，$\rho_{n+1}\le\kappa$ |

最后一行只用[有限生成式及对角集合](MS_REPAIR_BOUNDS.md)。初始 $S$ 有一份带参数的定义子集缺失，故 $\rho_{n+1}\le\kappa$。沿该侧无下降图，$\kappa$ 以下逐点固定，$J_\lambda$ 不变，未增加 $\kappa$ 子集。把缺失集合的定义用参数像搬到末端，它仍然缺失。若是对方真初段，由可接受性，下一层就坍缩 $\lambda$。这里没有把 Dodd 支撑预先认成标准参数。

因此 $B=D$。若两边都有下降，首次不健全的次数相同，$\zeta$ 相同，两边最后下降的实际来源和图是同一壳的传递坍塌。两条非平凡图将导出相容行，矛盾。若两边都从 $W$ 无下降，用[厚集传输篇 §4](MS_THICK_TRANSFER.md)的相同结论。

若 $S$ 是集合型，从该根无下降所得的模型很小，不可能等于完整大根的无下降结果。仅余与单根 $W$ 侧的下降结果比较。若 $m<n$，违反 $n$-健全性。若 $m>n$，则 $\rho_{n+1}\ge\rho_m\ge\lambda$，矛盾。若 $m=n$，单根侧是普通树，贴近性给 $\rho_{m+1}$ 等于最后下降实际作用段的相应投射，至少为 $\lambda$，仍矛盾。至此集合型已排除，没有在 $\lambda$ 以外的坐标证明同样的结论。

若 $S$ 为高度型，剩下两张完整无下降图
$$
 i:W\longrightarrow B,\qquad j:S\longrightarrow B,\qquad
 j\upharpoonright\kappa=\mathrm{id}.
$$

## 2　修正只引入有限个高参数

在高度型分支，按[共同来源 §§2–3](MS_JOINT_SOURCES.md)及[修正与长超幂交换](MS_ORDER.md)写
$$
 W\xrightarrow{a}Q_{\beta_*}\xrightarrow{\chi}S,\qquad u=\chi a .
$$
第一段由一条完整的原树分支和有限次沿下标回溯取得的修正超幂组成。起点必为整个无下降树模型，小段经这几次小支撑超幂仍小。第二段是底集为 $\bar\kappa$、支撑取自 $\kappa$ 的直接长超幂。各个修正底集更小。每步将最大基数的外部共尾度 $\tau$ 保持，且保持稳定性，见[厚集传输篇 §3](MS_THICK_TRANSFER.md)。由同篇式 (3)，
$$
 i=ju,\qquad d=\operatorname{crit}i\le\operatorname{crit}\pi<\kappa . \tag{1}
$$
后一个界用 $\chi$ 在低段按 $\pi$ 作用，及序数嵌入不会把已被提高的点降回来。

再说明存在一个固定有限元组 $t$ 使
$$
 S=H^S\big(u[W]\cup\kappa\cup\{t\}\big). \tag{2}
$$
原树直到第一次有不低于相应低基数的生成元以前，每个支撑都可以改写成低坐标。沿主分支，后续图固定各个早先的生成元，极限取代表。原树模型因此由 $W$ 的像和第一个低基数以下的点生成。每次修正由旧来源像、本次低基数以下的点和[第二型有限支撑篇 §5](MS_FINITE_SUPPORT.md)的一批有限高坐标生成，比较 [MSS 3.4–3.6](https://arxiv.org/pdf/math/9702207#page=26)。临界点就是前一个低基数，所以旧低点逐点不动。旧高参数取像，再加本次参数，仍为有限列。最后 $\chi$ 送 $\bar\kappa$ 以下的点到 $\kappa$ 以下，本身也只用 $\kappa$ 以下的有限支撑。逐项代入即得 (2)。这里只用有限生成，无需求出 $S$ 的最小类参数。

### 2.1　高处只在低段相同也够

若在[高处准备背景](MS_HIGH_SEEDS.md)时把本篇的 $\kappa$ 取为奇异强极限，工作根有无界多基数，则 §1 的长终点改用[长比较篇](MS_LONG_END.md)。集合型一侧不能与高度保持的一侧走到 $\Omega$ 才相等。两侧完整时允许在 $\Omega$ 结束。若都从 $W$ 出发，按[延拓篇 §5](MS_STACK_MAP.md)和[首次分歧篇 §§2–4](MS_FIRST_FORK.md)仍不可能。末分支从 $S$ 出发时，用 $\kappa^+\subseteq\operatorname{Def}^W$ 得
$$
 i\upharpoonright J_{\kappa^+}^W
   =ju\upharpoonright J_{\kappa^+}^W . \tag{2a}
$$
这里上标 $+$ 是背景后继。沿树的原生成表示与式 (2) 不变，式 (1) 中的临界点界也随 (2a) 成立。

对 $x\subseteq\kappa$、$x\in S$，可以把式 (2) 写为
$$
 x=u(f)(b,t),\qquad b\in[\kappa]^{<\omega},\qquad f\in J_{\kappa^+}^W . \tag{2b}
$$
关键是 $t$ 的每个坐标都严格小于 $u(\kappa)$。每次新增的高坐标小于那次短扩张子对自身临界点的像，而该临界点小于 $\bar\kappa$，不超过前面复合图所送的 $\kappa$。旧坐标的上界沿后续图一起移动。普通低坐标也满足该界。因此将 (2) 所用的固定定义在 $W$ 中以坐标为变量，作成 $\kappa$ 的有限幂上的函数。无唯一值时给空值，成功时输出其值与 $\kappa$ 的交。所有其它像参数都并进函数定义。图遗传大小至多 $\kappa$，由可接受性得 (2b)。在实际输入处截到 $u(\kappa)$ 不会丢掉 $x$ 的成员。于是
$$
 j(x)=i(f)(b,j(t))
$$
由 (2a) 就能得到。以下式 (3) 在末模型中仍用 $j(t)$，再逐步回拉。高处有最大基数但使用预迭代的情形改用[种子篇式 (3)](MS_HIGH_SEEDS.md)给出的整图相等。

## 3　将所有 $\kappa$ 子集统一拉回第一步

令 $\mathcal U$ 是 $W$ 侧的普通树，$E$ 为末分支第一条边所用的行，$P=\operatorname{Ult}(W,E)$。行的供体可以是另一节点。$S,W$ 均高 $\Omega$，在基数 $\lambda$ 上均无行，故实际行号严格大于 $\lambda$，自然长度至少为 $\lambda$，见[片段码篇 §2](MS_FRAGMENT_CODE.md)。从 $P$ 起末分支各图逐点固定 $\kappa$，包括序数 $\kappa$ 自身。

在此分支各站 $R$ 写 $i_R:W\to R$。考虑下列关于一个参数 $p$ 的陈述。每个 $x\subseteq\kappa$、$x\in W$，都能写成
$$
 x=\{\xi<\kappa:R\models\varphi(\xi,i_R(w),v,p)\},
 \qquad w\in W,\quad v\in[\kappa]^{<\omega}. \tag{3}
$$
公式和 $w,v$ 可随 $x$ 改变，$p$ 不变。在 $B$ 中取 $p=j(t)$ 就够。确实 $x\in S$，按 (2) 将它定义出来，沿 $j$ 得 $j(x)$ 的定义。由 (1) 像参数恰为 $i(w)$，而 $j(x)\cap\kappa=x$。

取从 $P$ 开始有此性质的最早一站。若为真极限，$p$ 从较早站来，沿图初等性及 $\kappa$ 以下点的固定性将式 (3) 同时拉回。若为后继 $R'=\operatorname{Ult}(R,F)$，写 $p=[b,f]_F$。对每个 $\xi$，式 (3) 右端等价于
$$
 \{q:R\models\varphi(\xi,i_R(w),v,f(q))\}\in F_b .
$$
$R$ 完整，左边的测试集合由分离得到。普通单根树的贴近性给 $F_b$ 一份带参数的统一定义，见 [Steel 2.22](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=20) 和[片段码篇 §1](MS_FRAGMENT_CODE.md)。把 $f$ 和这一个定义参数合并即得 $R$ 中的参数。无需把整条 $F$ 作为 $R$ 的元素。两种情形都违反最早性。因此 $P$ 有式 (3)，记其参数为 $s$。

## 4　一次因子分解

写 $s=[a,f]_E$，取 $A=(\kappa+1)\cup a$，$a\subset\nu(E)$ 有限。令
$$
 k:\operatorname{Ult}(W,E\upharpoonright A)\longrightarrow P
$$
为因子图。其像含 $i_P[W]$、$s$ 和 $\kappa+1$ 的每个元素。对式 (3) 在 $P$ 中作分离，所得集合有唯一的定义，故在 $k$ 的像中。$k$ 固定 $\kappa$ 及以下各点，所以逆像就是原来的 $x$。这直接给出
$$
 \mathcal P(\kappa)\cap W\subseteq
       \mathcal P(\kappa)\cap\operatorname{Ult}(W,E\upharpoonright A).
$$
现在用[片段码篇 §§3–5](MS_FRAGMENT_CODE.md) 在 $W$ 内取得一张有限高坐标的表，再用[局部弱覆盖 §5](MS_LOCAL_COVERING.md) 的短值函数枚举得矛盾。

与 [JS 第 31–32 页](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=31) 对照，本证明在低背景省下了目标末模型的带参壳性质、它沿尾段的逐站传递和最后因子像的厚性。前面的共同来源、可迭代性、有限修正的生成界和普通树的贴近性仍各有用途。
