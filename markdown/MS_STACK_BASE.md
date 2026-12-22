# 堆栈的被动层与第一次投射

本篇和[低表对齐](MS_STACK_ALIGN.md)、[压扁边界](MS_STACK_TOP.md)尝试在 MS 索引下证明 [Jensen–Steel 4.19](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=13) 的共尾度部分。对照 [Stacking mice 3.1–3.4](https://www.math.cmu.edu/~eschimme/papers/54.pdf#page=11)。后者用另一种索引、初始结构和向下扩张引理。这里让后继证据直接来自原构造序列，避免先把一个新原鼠认成可迭代的前鼠。

取正则高度 $\Omega=\mu^+$，$\mu$ 为共尾度 $\tau>\omega$ 的奇异强极限，实际只用[认证篇 §§2–3](MS_CERTIFICATION.md)的大小界。设 $R$ 是[构造数组](MS_ARRAY.md)的输出，基数在 $\Omega$ 下无界。采用禁止外部共尾度 $\tau$ 的极大选行，若另禁一个固定共尾度，也避开它。取壳时总令 $X\prec H_\Theta$ 包含相关集合，$|X|<\Omega$，$X\cap\Omega=\alpha\in\Omega$。这些条件在一条连续链的 club 多处成立。可同时取 $\alpha$ 为 $R$ 的极限基数，因为 $R$ 的基数闭且无界。记逆坍塌为 $\pi$，带下标 $\alpha$ 表示原像。

## 1　把每个投射到 $\Omega$ 的真段放回 $R$

考虑延伸 $R$、健全、可数可迭代、某个有限 $\rho_m(M)=\Omega$ 的 $M$。先取最小的 $m$。由低段规范编号，$R_\alpha=R\parallel\alpha$。我们需要
$$
 M_\alpha\triangleleft R . \tag{1}
$$
这里取 $R\triangleleft M$。$m>0$ 时以 $k=m-1$ 对 $M_\alpha\to M$ 用 [Schlutzenberg 1.1](https://arxiv.org/pdf/2011.10037#page=7)。临界点为 $\alpha$，且 $\rho_{k+1}(M_\alpha)=\alpha<\rho_k(M_\alpha)$。$\alpha$ 是 $M$ 的基数，因而没有 2(b)–(d)。第 1 项也不行，因为 $\rho_{k+1}(M)=\Omega>\alpha$。故 $M_\alpha\triangleleft M$，其高度小于 $\Omega$。只给可数可迭代性时，将所声称的凝聚反例一同取入可数壳，在该壳的坍塌上用 1.1。$\rho_\omega(M)<\Omega$ 也不可能。若有一份有界于 $\Omega$ 的缺失集合，取 $\alpha$ 越过它的定义域。坍塌后同一定义在 $M_\alpha$ 给出同一集合，在下一层就出现，故本来在 $R$。

$m=0$ 才须另作处理。$M$ 是第三型，$\nu(F^M)=\Omega$。取 $\alpha$ 为生成元的极限，超过 $(d^+)^M$，其中 $d=\operatorname{crit}F^M$。$\pi$ 在压扁域以下的序数上恒等，且 $F^{M_\alpha}$ 在 $\alpha$ 以下恰为 $F^M$ 的限制。平凡补全的行号也确实相同，因小函数全在 $J_{d^+}$，支撑低于 $\alpha$，合并支撑的等号和序相同。于是 $F^{M_\alpha}$ 就是 $\alpha$ 处的初段。$\alpha$ 为基数，初段条件只准它出现在 $M$ 的原序列上。得式 (1)。这也给出 $\rho_\omega(M)=\Omega$，按压扁语言用同一缺失集合反证即可。

若两只这样的鼠不可比，取同一 $X$ 保留分歧，式 (1) 矛盾。因此可按初段关系取并，即 [JS 4.9–4.10](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=10) 的 $S=S(R)$。每个上述 $M$ 的大小至多 $\Omega$，由健全生成式或第三型小函数表示得到，故这里可在集合中取并。

## 2　只取被动后继作共尾标记

记 $J(M)$ 为把 $M$ 的顶端并入序列，再加一个被动 Jensen 宏后继。若 $M$ 如 §1，对 club 多个 $\alpha$ 有 $J(M)_\alpha=J(M_\alpha)\triangleleft R$，因为宏后继处不可能是活动行号。索引必须为某个超幂中的后继**基数**，不能为序数 $\xi+\omega$ 这种宏后继高度。取 $M=R$ 也成立，此时用 $\alpha$ 在 $R$ 的基数性。

因此 $J(M)$ 健全且可数可迭代。对健全性的任一指定有限次数，失败会反射到一只真段。对可数可迭代性，任一从可数前鼠到 $J(M)$ 的初等图都可整体放进这样的 $X$，源被逐点固定，于是可数源已嵌入 $R$ 的真段。$J(M)$ 的投射不低于 $\Omega$，仍用 §1 的有界集合。又 $\rho_1(J(M))\le\Omega$，因为 $M$ 经生成式有一张从 $\Omega$ 出发的可定义偏枚举，在 $J(M)$ 中已有这张表，附上有限 rud 名即得后继上的一级偏枚举。第三型用小函数和有限支撑的枚举，$M=R$ 时用规范层编号。一级偏枚举的对角化给所需上界。

故堆栈没有末项，有共尾多的被动、一级投射为 $\Omega$ 的标记。每个标记及其下一层都在堆栈内，故 $\Omega$ 为 $S$ 中最大基数。反设
$$
 \eta=\operatorname{cf}^V(\operatorname{ht}S)<\Omega .
$$
取严格递增的共尾标记 $M_i$，$i<\eta$。把整列和每一项放进最初的壳。沿长 $\Omega$ 的连续递增链 $X_\alpha$ 工作，取 club $C$ 使 $X_\alpha\cap\Omega=\alpha$，$\alpha$ 为 $R$ 极限基数，并使 §1 对全部标记成立。后继壳可一律对可数列闭合，故在不可数共尾度的极限处也如此。这里用的是 $|\xi|^\omega<\Omega$ 对每个 $\xi<\Omega$ 成立。

对 $\alpha\in C$ 写 $\lambda_\alpha=\operatorname{ht}S_\alpha$。由式 (1) 对标记取并得
$$
 S_\alpha=R\parallel\lambda_\alpha,\qquad
 \operatorname{cf}^V\lambda_\alpha=\eta,\qquad
 \alpha<\lambda_\alpha\le(\alpha^+)^R . \tag{2}
$$
最后一个不等式用 $S_\alpha$ 中最大基数为 $\alpha$。

**$S$ 本身不能投射到 $\Omega$ 或以下。** 若有这种投射，$S_\alpha$ 也有相应投射到 $\alpha$ 或以下。此时 $\lambda_\alpha$ 处不可能另有活动行。否则按相干性，$S_\alpha$ 是活动超幂在该行号这个基数处的被动段，不会有这样的投射。具体说，段上的固定公式所定义的小子集，在超幂中由集合满足关系取得，再由基数层的可接受性回到该段。故 $S_\alpha$ 是 $R$ 的真正被动初段。由上面的可数壳证明，$S$ 健全、可数可迭代，投射不能低于 $\Omega$。等于 $\Omega$ 时可取 $J(S)$，违反取并的定义。

## 3　排除恰好到达内部后继

取 $\alpha\in C$，外部共尾度不可数且不在被禁集合中。若 $\lambda_\alpha=(\alpha^+)^R$，有
$$
 \pi_\alpha:H_{\alpha^+}^R\longrightarrow S,\qquad
 \pi_\alpha(\alpha)=\Omega .
$$
左端就是式 (2) 的 $S_\alpha$。$\alpha$ 在这个源中正则，否则短共尾图的像无法共尾到 $\Omega$。它又是极限基数，故按低处 GCH 不可达。源有带序列的分离、替代和规范选择，目标由初等性同样具有所有这些性质。$R$ 及 $S$ 在 $\Omega$ 以下一致。

对这张图照[自然截点篇 §§1–5](MS_FIRST_SEGMENT.md)取 $d=\alpha$、最终临界点像为 $\Omega$。其中用到的中间因子目标只需要 $S$ 的最大基数是不可达的 $\Omega$、$V_\Omega$ 在其中为集合、低段与 $R$ 一致，均由上段得到。若直到第一次临界点像与支撑界相等都无遗漏，按[内部片段](MS_FRAGMENT_WOODIN.md)和自然截点篇 §5 的两种情形矛盾。故有一个未吸收的候选，其校正见[多取一个坐标](MS_EXTRA_COORDINATE.md)。

这次有来自 $H_\Theta$ 的整张坍塌图，坍塌域对可数列闭合，且含 $S_\alpha$。由[高处壳的认证](MS_CERTIFICATION.md)，每个上述候选都通过可数测试。因此在[实际构造阶段](MS_STAGE_TIMING.md)及[临时头判断](MS_ARRAY.md)之后又必被吸收，矛盾。这一处仍依赖临时头初段定理的准确适用条件。这里无需对许多厚壳按颜色取交。

## 4　从严格不等式取得实际模型

取上述允许的 $\alpha$，有 $\lambda_\alpha<(\alpha^+)^R$。令 $P_\alpha$ 为高度至少 $\lambda_\alpha$ 的第一个带实际顶行的 $R$ 初段，使 $\rho_\omega(P_\alpha)\le\alpha$，其中也允许顶行为空。其存在性由首次坍缩 $\lambda_\alpha$ 的层给出，详见[首次坍缩篇 §§1–4](MS_FIRST_COLLAPSE.md)。反方向由[同篇 §6](MS_FIRST_COLLAPSE.md)在下一层枚举原始高度，故
$$
 \rho_\omega(P_\alpha)=\alpha,\qquad
 (\alpha^+)^{P_\alpha}=\lambda_\alpha . \tag{3}
$$
后一式允许后继恰为原始高度。若 $\lambda_\alpha$ 在内部，早已有对它以下每点的枚举，但尚未有对它的枚举。等号 $\rho_\omega=\alpha$ 用 $\alpha$ 在 $R$ 中为基数。若 $P_\alpha$ 高度恰为 $\lambda_\alpha$，必为活动段，因为 §2 已排除被动 $S_\alpha$ 在此投射。

选一个不可数正则 $\theta<\Omega$，不等于 $\eta$ 且未被禁止。在 $\tau$ 以上有足够多的后继基数可选。取平稳多的 $\beta\in C$，$\operatorname{cf}^V\beta=\theta$。按式 (3) 第一次等于 $\beta$ 的投射次数分为两路。

* 若 $\rho_{n+1}(P_\beta)=\beta<\rho_n(P_\beta)$，见[普通次数的低表对齐](MS_STACK_ALIGN.md)。
* 若 $\rho_0(P_\beta)=\beta$，则为自然长度 $\beta$ 的第三型。其原始高度恰为 $\lambda_\beta$，因为该段无大于自然长度的基数。见[单独处理压扁边界](MS_STACK_TOP.md)。

平稳地固定其中一类即可。在两种情形，矛盾都会来自一个真正越过 $S$ 的带行前鼠，或在 $S$ 的高度恰好多出一行。
