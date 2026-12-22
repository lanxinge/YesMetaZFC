# 从一张低图延拓到堆栈

本篇处理 [JS 4.22–4.23](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=14) 在本次比较中的用法。取高度 $\Omega$，厚集参数 $\chi=K^+$，其中 $K$ 是[高处要覆盖的奇异强极限](MS_HIGH_SEEDS.md)。这里 $W$ 的基数在 $\Omega$ 下无界，$S=S(W)$，$\operatorname{cf}^V\operatorname{ht}S\ge\Omega$。$S$ 的集合论取自[被动延续篇](MS_PASSIVE_STACK.md)。本篇的迭代图先只考虑 $i:W\to R$ 完整且 $i[\Omega]\subseteq\Omega$ 的情形。$R$ 也高 $\Omega$。当 $i$ 为几次图的复合时，低处长超幂的底集和支撑只到 $K$，普通树允许达到 $\Omega+1$。长树只在最后一次比较使用。

## 1　延拓的良基性先于极大性

取 $i$ 导出的全长 $\Omega$ 的扩张子。以 $S$ 中域为 $\xi<\Omega$ 的有限幂的函数取商，记为 $T$，自然图记为 $i^*$。对每一固定公式，点态表与规范选取的见证函数在 $S$ 中，表又在 $W$ 中，故能作完整的 Łoś 归纳。

取 $X\prec H_\Theta$，$X\cap\Omega=\alpha$，记逆坍塌为 $\pi:H\to H_\Theta$。要求 $\alpha$ 为 $W,R$ 的极限基数，闭于 $i$。在 $H$ 中原来的商关系坍为
$$
 A=\pi^{-1}(S)=W\parallel\lambda,\qquad
 U=\operatorname{Ult}(A,E_i\upharpoonright\alpha).
$$
只有支撑、参数和相应低测试参加判定，故这也是外部同一个商。由[截段篇 §1](MS_STACK_CUT.md) 它有求值图进 $i(A)$。若 $T$ 不良基，取 $X$ 时放入下降列，就得矛盾。故 $T$ 良基，$T\parallel\Omega=R$。最后一式用全体 $\Omega$ 以下的单坐标投影、$\Omega$ 在 $S$ 中正则，以及层级规范名字。每个元素由有限支撑和像参数表示，$i^*$ 在高度上共尾，用的是每个函数的值域为 $S$ 的集合。于是
$$
 \operatorname{cf}^V\operatorname{ht}T
       =\operatorname{cf}^V\operatorname{ht}S\ge\Omega .
 \tag{1}
$$
这部分只用到 $X$ 的坍塌和求值，不用已经选定长树末分支，故可逐个应用于[长度终点篇](MS_LONG_BRANCH.md)的较早节点。

## 2　壳为什么可以选到所需的连续点

取连续链 $X_\xi$，每一后继含前面的链。取壳时还让 $H_{(2^{\omega_1})^+}$ 逐点在壳内，实际工作高度可容纳这个要求。它保证关于一个给定前鼠的可数可迭代性可在 $H$ 中判断。对可数根，树与策略均可由这一范围的集合编码。对任一进入给定模型的可数根图，在 $H$ 内给出时也是外面的真实图，所需的可数根策略也在 $H$ 内。这里用到的方向是从外部可数可迭代性传到 $H$ 内。

在共同闭点 $\alpha$ 上取 $\operatorname{cf}^V\alpha=\chi$。因式 (1) 在源端的共尾度界，$X_\xi$ 所见的堆栈高度有界，且每一后继越过以前的上确界。故
$$
 \operatorname{cf}^V\lambda=\operatorname{cf}^V\alpha=\chi.
$$
若 $A$ 未到 $(\alpha^+)^W$，取 $P$ 为[截段篇](MS_STACK_CUT.md)的第一只投射段。设 $P$ 活动，$\rho_1(P)\le\alpha$，$c=\operatorname{crit}F^P<\alpha$。只在 $P$ 为第一、二型或 $\rho_0(P)=\alpha$ 时需要并断言
$$
 \operatorname{cf}^V((c^+)^P)
   =\operatorname{cf}^V\operatorname{ht}P
   =\operatorname{cf}^V\lambda=\chi. \tag{2}
$$
第一式用[出现高度引理](MS_ACTIVE_DOMAIN.md)，即 [Steel 2.9](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=14) 的两向界。第二式在 $\rho_0=\alpha$ 时源于 $\operatorname{ht}P=\lambda$。若 $\rho_0>\alpha$，用[低表篇 §2](MS_STACK_ALIGN.md) 的第零次有界成功包，给出 $\rho_0$ 与 $\lambda$ 的共尾度相同。若为第三型且 $\rho_0>\alpha$，不作这两个共尾度的认同。[MSS 2.5.1](https://arxiv.org/pdf/math/9702207#page=20) 的额外连续性只在第一、二型第零次需要，第三型仅在 $\rho_0=\alpha$ 的独立证明中用到 $b$ 的连续性。

对所需的 $b$，因 $\alpha$ 为 $W$ 的极限基数，$b=(c^+)^W$。沿完整普通树逐步搬运，任何一步都不会以该内部后继为临界点，故图在此处连续。这里用临界点在完整的实际前驱中不可达，亦可用前驱与供体在临界点以下的共同低段。有限修正及壳长超幂的代表底集至多 $K<\chi$，在这些点上由外部共尾度直接连续。于是[截段篇](MS_STACK_CUT.md)的额外条件已满足。

## 3　若在 $\Omega$ 才结束，先截到分支上的 $\alpha$

若普通树部分长小于 $\Omega$，把全部用过的支撑及其必要的后续像界在 $\alpha$ 以下，置 $R'=R$、$v=i$。若实际用行共尾到 $\Omega$，取 $\alpha$ 在末分支上且越过初始备用列。令 $R'$ 为实际节点 $M_\alpha$，$v$ 为从 $W$ 到该节点的图，$i=jv$。后续临界点至少为 $\alpha$，故 $v$ 与 $i$ 在 $W\parallel\alpha$ 上相同。$R'$ 与 $R$ 在 $\alpha$ 的子集上相同。临界点严格高时用固定性，等于 $\alpha$ 时用树边对临界点子集的保持。继而两边在相应后继以前相同。

每个 $R'$ 中的对象由 $v[W]$ 和 $\alpha$ 以下的有限支撑生成。沿主分支逐次代入，极限回到较早的一站。已经用过的普通行的生成元在余图下逐点固定。初始几次修正或额外长超幂的支撑总数小于 $\Omega$，取 $X$ 时让它们在最终模型中的像小于 $\alpha$，故在较早站也足够。因 $v$ 在 $\alpha$ 以下与 $i$ 相同，§2 的连续性对 $v$ 也成立。

在这里使用 $R'$ 的相关真段有通常的可数迭代性。原树确实继续时，对任一给定的可数来源和图，连同已给定的树取入可数壳。早先极限处因有下一行而由[唯一性](MS_MULTI_BRANCH.md)确定，在[分支递推](MS_SURVIVAL.md)中实现这段历史，再对真段回溯。若 $R'$ 是短树完整终点，其高度 $\Omega$ 严格超过此前行号上确界，又没有 Woodin，按同一唯一性计算保留末分支。对于由 $\pi$ 的长超幂取得的完整根，先对可数多个代表用可数闭包从下方同时实现各真值表。所需的是对首段使用凝聚的可数迭代性，不是任意无限多次重启的策略。

## 4　短壳中的最大性

$U$ 由 §1 给出。用 $v$ 作求值图，$U\to v(A)$ 固定 $\alpha$ 以下且把 $\alpha$ 送到 $v(\alpha)$。对 $U$ 内共尾多的一级投射标记用[堆栈起点 §1](MS_STACK_BASE.md) 的凝聚，知 $U$ 是 $R'$ 的被动初段。若 $v(\alpha)=\alpha$，标记及每一成员都由 $\alpha$ 枚举，直接逐点相同。若 $v(\alpha)>\alpha$，对每一标记用 1.1 的基数情形。这些标记在外部是真可数可迭代的，故 $H$ 内也如此，得到
$$
 U\unlhd S(R\parallel\alpha)^H,\qquad
 \operatorname{ht}U\le(\alpha^+)^{R'} .
$$

若 $A=H_{\alpha^+}^W$，则 $v(\alpha)=\alpha$。因为每个低于 $v(\alpha)$ 的序数都由 $v$ 的小支撑表示，可将代表限在某个 $\xi<\alpha$ 的有限幂上且输出在 $\alpha$ 内。在 $W$ 中 $\alpha$ 正则，故函数在 $A$ 内且有界。于是 $U=H_{\alpha^+}^{R'}$，对 $\alpha$ 子集的所有代表同样截取得到。否则按[截段篇 §§2–3](MS_STACK_CUT.md)，在 $U$ 之上有 $R'$ 的第一只投射段 $Q$。

若 $S(R\parallel\alpha)^H$ 比 $U$ 长，把 $S(R)$ 预先放进 $X$，则这个上方堆栈的壳原像在 $(\alpha^+)^{R}$ 以内，且与 $R'$ 一致。这来自对壳里每一个投射标记取凝聚。故 $A$ 为整个 $H_{\alpha^+}^W$ 时立即矛盾。否则上述 $Q$ 已在 $H$ 中，因为壳原像内有共尾多的投射标记，其中某个严格长于 $U$，可选其中第一只所需的投射段。由[截段篇 §4](MS_STACK_CUT.md)用 $Q$ 和壳内的低图 $i\upharpoonright(W\parallel\alpha)$ 恢复 $P$。$P$ 是 $W$ 的真实可迭代初段，故 $H$ 内也看到它是延长 $A$ 的合法投射段。违反 $A=S(W\parallel\alpha)^H$。这样得到
$$
 T=S(R).
$$

**只比较两个延拓的情形。** 若末端的 $R$ 尚未给出独立策略，但有两张所述来源图到达同一 $R$，上述证明直接比较两个 $U$。它们都在 $R$ 的同一后继层以前，较长的一方在 $H$ 中给出较短一方所需的 $Q$。故两张图在上方的被动目标完全相同。不必先为这个终点另建一套全部策略。

## 5　厚性传输的两个方向

从一个强厚集的点 $x$ 出发，$(\operatorname{cf}x)^S<\Omega$，因为外部共尾度为 $\chi<\Omega$。该内部共尾度不是 $W$ 上的总行临界点。沿普通完整边，若临界点与之相同，直接或用[真正树边的测度回拉](MS_STABLE_HEIGHT.md)矛盾。初始低界回跳与修正、壳图则用底集大小小于 $\chi$。因此延拓在该点连续。这个计算可逐步进行，因为支撑代入给复合图的延拓等于延拓的复合，极限时每个有限支撑来自较早站。即使暂不要求某个中间堆栈的极大性，§1 的延拓也有这些性质，关于其 $\Omega$ 以下序列的判断由初等性传递。

所以任一源强厚集的像仍强厚。它无界由式 (1) 前的共尾性，$\chi$-闭由逐点连续和源闭性，内部共尾度条件由初等性。反过来对任一目标强厚集 $D$，把源强厚集 $C$ 缩到 $C\cap(i^*)^{-1}[D]$。在 $i^*[C]$ 与 $D$ 的交上取逆像即可知它仍强厚。由定义壳的两个包含得
$$
 i^*[\operatorname{Def}^W]=\operatorname{Def}^R .
$$
对两张有相同目标的图，定义壳上的同构唯一，故它们在源定义壳上相同。特别当 $\chi\subseteq\operatorname{Def}^W$，两图在 $J_\chi^W$ 相同。这里没有假设不同堆栈的高度在外部相等，也没有把高度上的厚点当作 $\Omega$ 以下的固定点。
