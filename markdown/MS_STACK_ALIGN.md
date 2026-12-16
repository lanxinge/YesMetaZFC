# 在两个共尾度不同的位置对齐低表

接[堆栈起点 §4](MS_STACK_BASE.md)。这里尝试把 [Stacking mice 第 13–15 页](https://www.math.cmu.edu/~eschimme/papers/54.pdf#page=13) 的两个塔换成一条连续链。使用已经在去闭包论证中出现的[有界真值表](MS_POSITIVE_DIAGRAM.md)和[由低段确定整只前鼠](MS_SET_PULLBACK.md)。不假定待拼接超幂的投射正确。

设 $A$ 是已固定次数 $n<\omega$ 的平稳集。对 $\alpha<\beta$ 在 $C$ 中，记 $v_{\alpha\beta}=\pi_\beta^{-1}\pi_\alpha$ 在 $S_\alpha$ 上的限制。对 $\beta\in A$ 有
$$
 \rho_{n+1}(P_\beta)=\beta<r=\rho_n(P_\beta),\qquad
 \operatorname{cf}^V\beta=\theta\ne\eta=\operatorname{cf}^V\lambda_\beta .
$$
由于 $\lambda_\beta$ 是后继或高度，$r\ge\lambda_\beta$。对第三型，$\nu>\beta$ 是基数，故也不低于 $\lambda_\beta$。写 $p$ 为 $P_\beta$ 的标准参数列直至第 $n+1$ 级，含语言要求的低阶常数。

## 1　两个递增族

在压扁载体内设
$$
 H_\alpha=\operatorname{Hull}_{n+1}^{P_\beta}(\alpha\cup\{p\}),\qquad
 B_\alpha=v_{\alpha\beta}[S_\alpha].
$$
$\alpha$ 沿 $C\cap\beta$ 趋于 $\beta$，先将 $A$ 交上 $C$ 的极限点集。前者的并为整个载体，后者的并为 $S_\beta$，分别用健全性和壳链连续性。每个 $\beta$ 只用下述选择两次。

**共尾度计算。** 若 $z_i$，$i<\eta$，都在某递增族的并中，其指标的共尾度为 $\theta$，则某一项已含共尾多个 $z_i$。当 $\eta<\theta$ 可一次越过全部出现指标。若 $\theta<\eta$，沿长 $\theta$ 的共尾子列，若每站所含编号在 $\eta$ 有界，其并也有界，矛盾。

把它先用于 $H_\alpha$ 及 $M_i^\beta=\pi_\beta^{-1}(M_i)$ 连同各自的一级标准参数。这些标记均为被动真段。对所有足够大的 $\alpha$，有
$$
 B_\alpha\subseteq H_\alpha .
$$
因为 $x\in S_\alpha$ 在任一足够晚的 $M_i^\alpha$ 中都由 $\alpha$ 以下的有限实参与该标记的一级标准参数生成。取一个被捕获的 $i$，把项送上去。在 $H_\alpha$ 中对相应的集合标记作满足关系的有界求值，所得即为 $v_{\alpha\beta}(x)$。尤其 $\beta\in H_\alpha$。

## 2　低表给出反向包含

选规范的 $r\Sigma_{n+1}$ 生成程序 $h$，实参为有限个小于 $\beta$ 的序数和语法号，固定参数 $p$。用实际元组作输入。取按包含递增的部分图 $h_s$，覆盖 $h$ 的所有序数输出中低于 $r$ 的部分。

* $n>0$ 时按[真例篇 §§2–3](MS_POSITIVE_DIAGRAM.md)取 $s<r$ 的 $r\Sigma_n$ 理论，把成功证书及输出序数都限制在该阶段，$h_s\in C_0(P_\beta)$。
* $n=0$ 时按[回拉篇 §2](MS_PULLBACK.md)取最早成功包在给定规范序位置以前的部分。序数高度 $r$ 不必作为内部常数。

记 $T_s$ 为只保留低于 $\lambda_\beta$ 的输出所得的图。若 $\lambda_\beta$ 是所在载体的高度，则取所有序数输出。其值域严格有界于 $\lambda_\beta$，因为图为成员，定义域至多 $\beta$ 大，且内部后继不接受这样的共尾函数，见[可逼近性篇 §2](MS_APPROACHABILITY.md)。故其遗传大小至多 $\beta$，于是
$$
 T_s\in J_{\lambda_\beta}=S_\beta .
$$
这些值域上确界非降且共尾于 $\lambda_\beta$。所以有共尾的 $\eta$ 项 $T_{s_i}$ 已覆盖全部低输出。确实，若所取阶段有界，一个更晚的阶段就会有无界值域。相同的计算也给出 $n>0$ 时 $\operatorname{cf}^V r=\eta$。

把 §1 的选择用于 $B_\alpha$ 和这些表。对足够大的 $\alpha$，$B_\alpha$ 含共尾多个 $T_{s_i}$。任取 $\xi\in H_\alpha\cap\lambda_\beta$，有一次输入为 $\alpha$ 以下元组的成功计算取得它。将该元组代入一张足够晚且属于 $B_\alpha$ 的表，得 $\xi\in B_\alpha$。用被动层的规范低序数名字，同样得到
$$
 H_\alpha\cap S_\beta=B_\alpha . \tag{1}
$$
在这里无需把整个 $H_\alpha$ 的满足关系做成一个属于 $S_\beta$ 的集合。

## 3　由对齐识别首次投射

再增大 $\alpha$，把 $p$ 的各位坚固性见证、低阶见证和必要的活动参数放进 $H_\alpha$。若为第三型，还放入表示自然长度的小函数名字与各坐标。它们都是从整个壳并取得的固定有限多个对象。壳在 $\rho_n$ 上共尾。$n>0$ 时，对每个 $\xi\in H_\alpha\cap\lambda_\beta$，可在壳内取枚举到 $\xi$ 的 $n$ 级理论证书界，这是原成功计算的一部分。若这些界有界于 $r$，§2 的一张表就有无界低输出，违反有界性。这里 $B_\alpha$ 包含每个标记的高度，故在 $\lambda_\beta$ 中共尾。第零次同理用成功包，若壳的序数有界，所有这些包都在同一初层中。

令 $q:P^*\to P_\beta$ 为 $H_\alpha$ 的逆坍塌。由[还原篇 §§3–4](MS_SET_PULLBACK.md) 的普通壳定理、共尾性及标准参数最小性计算，$q$ 为 $n$-嵌入，$P^*$ 对 $\alpha$ 健全，$\rho_{n+1}(P^*)\le\alpha<\rho_n(P^*)$。第三型在压扁域取壳，由上述名字保证扩张到原始高度时将自然长度送到自然长度。由式 (1) 及坍塌唯一性，
$$
 P^*\parallel\lambda_\alpha=S_\alpha,\qquad
 q\upharpoonright S_\alpha=v_{\alpha\beta},\qquad q(\alpha)=\beta .
$$
若 $\lambda_\beta$ 为内点，把它也预先放进壳，故 $\lambda_\alpha$ 为对应的后继。如果它恰是压扁高度，则两边都按该高度读。若它为第三型的自然长度，未压扁载体中的基数性由相应移位给出。

应用 [Schlutzenberg 1.1](https://arxiv.org/pdf/2011.10037#page=7)。$\alpha$ 是目标基数，且其下界严格小于目标的下一投射 $\beta$，故只能 $P^*\triangleleft P_\beta$。于是 $\rho_{n+1}(P^*)=\alpha$，用 $\alpha$ 在 $R$ 中为基数。早于 $P^*$ 的任何高度不低于 $\lambda_\alpha$ 的投射到 $\alpha$ 的段，都会在下一层坍缩 $\lambda_\alpha$。这违反它仍是后继的事实。恰高 $\lambda_\alpha$ 时，按原序列的实际顶行读。故
$$
 P^*=P_\alpha . \tag{2}
$$

## 4　沿平稳多个真段取极限

以上对每个 $\beta\in A$ 只要求 $\alpha\in C\cap\beta$ 越过一个界并是有式 (3) 的[允许位置](MS_STACK_BASE.md)。压低这个界，取平稳子集 $A'$ 使其上每对 $\alpha<\beta$ 都有式 (2)。相应的图 $q_{\alpha\beta}$ 自动复合，因为它送标准参数到标准参数，固定 $\alpha$ 以下各点，而这些参数与点已由规范项生成整个压扁域。未压扁域用唯一移位。故有一条真正的直接系统。

取其直接极限 $Q$。按结构语言取隶属、序列及顶端谓词，先在压扁域上取也可。下降列若存在，所有代表和关系见证都可推到共同一站，矛盾。外延性由同一站区分不同集合的一个元素见证。故可用传递坍塌。记极限图为 $q_\alpha$。

**为什么能使用完全初等的坍塌。** 此处不能从 $n$-嵌入直接声称极限图完全初等。另取连续小壳链 $Y_\xi$，包含极限、各站及全图系统，使得对落在某个固定 club 内的所有 $\beta\in A'$ 都有
$$
 Y_\beta\cap Q=\operatorname{ran}q_\beta . \tag{3}
$$
左向用壳内每个元素有某站的代表，站号小于 $\beta$。反向将 $\beta$ 限于 $A'$ 的极限点。对 $P_\beta$ 的每个对象，由健全生成式取有限低参数，取一个较早站 $\alpha\in A'$ 超过它们。同一规范项在 $P_\alpha$ 上也成功，因为 $q_{\alpha\beta}$ 是双向的次数嵌入。故该对象来自这一站。早先的 $P_\alpha$ 及其像大小都小于 $\Omega$，令 $\beta$ 也闭于这些大小，便逐点在 $Y_\beta$ 中。若取原始域，第三型的额外成员以小函数和有限支撑表示，这些数据仍可在某一较早站同时取得。至此才由式 (3) 得到完整的结构反射。

由式 (1)，低段系统的极限是 $S$。在 $\Omega$ 以下逐点固定，以上各点用标记的规范 $\Omega$ 编号取代表。每个 $P_\beta$ 在该被动段之后有更多高度或在其上有一条活动行。把 $S$ 及整个低段系统也放进 $Y_\beta$，由式 (3) 得 $Q$ 在同一意义下超过 $S$。$Q$ 健全，$\rho_{n+1}(Q)=\Omega$，并且可数可迭代。最后一项对任意给出的可数源和初等图，将值域的可数多个对象放到同一个满足式 (3) 的站，便得到进入 $P_\beta$ 的初等图。与 $S$ 的定义矛盾。

这条路线保留标准的前鼠壳定理、凝聚和次数嵌入理论。它省去了对每个 $\alpha$ 先制造一只可能降投射的上方鼠，再选另一条链辨认该鼠的原像。
