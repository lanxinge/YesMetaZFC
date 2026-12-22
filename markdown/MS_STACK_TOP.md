# 当第三型的自然长度恰为壳临界点

接[堆栈起点 §4](MS_STACK_BASE.md)。设平稳多个 $\beta$ 的第一只投射段为
$$
 P_\beta=(S_\beta,F^\beta),\qquad
 \nu(F^\beta)=\beta,\qquad \operatorname{lh}(F^\beta)=\lambda_\beta .
$$
此时 $\rho_0(P_\beta)=\beta$，不能照用[普通次数的壳](MS_STACK_ALIGN.md)。以下直接在被动层 $S_\beta$ 处理顶行。取 $\theta=\operatorname{cf}^V\beta>\tau$，$\theta\ne\eta=\operatorname{cf}^V\lambda_\beta$，故可在 $\beta$ 下几个 club 的交内取任意高的点。记 $v_{\alpha\beta}=\pi_\beta^{-1}\pi_\alpha$ 限于 $S_\alpha$。

## 1　整片可见的高度

固定 $\beta$，写 $F=F^\beta$，$d=\operatorname{crit}F$，$b=(d^+)^{P_\beta}<\beta$。所有这些低层都由 $R$ 读。对 $d<\xi<b$ 取
$$
 T^\beta_\xi=F\cap\big([\beta]^{<\omega}\times J_\xi^R\big).
$$
由 [Steel 2.9](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=14)，$T^\beta_\xi\in S_\beta$，而它们的最早出现高度在 $\lambda_\beta$ 共尾。两个共尾度方向的统一证明见[出现高度引理](MS_ACTIVE_DOMAIN.md)。这里取的是**全部**低于 $\beta$ 的支撑，只限制被测集合。为说明这个方向的重要性，重述计算。

在活动超幂 $U$ 中，取 $J_\xi$ 中各元数测试集合的一张 $d$ 长枚举的像，再截到 $d$。其各项正是原测试的像，用有限元组判定隶属得到整片。片的遗传大小至多 $\beta$，故属于 $J_{\lambda_\beta}^U=S_\beta$。若出现高度有界，任一 $A\subseteq\beta$、$A\in S_\beta$，用支撑 $a\subset\beta$ 和一个 $J_b$ 中的小函数表示。对 $\delta<\beta$ 判定 $\delta\in A$，所需的低测试都由该函数和有限投影算出，在某个共同 $J_\xi$ 中。这会在一个固定的较低层加上有限次闭包后读出全部这类集合，违反该超幂中 $\lambda_\beta=(\beta^+)$。因此出现高度无界。它们随 $\xi$ 非降，因为小片可由大片及界截取，若按宏层计可一律预留下一层。故可取共尾的 $\eta$ 个 $\xi$。也可直接取使出现高度共尾的 $\eta$ 个指标，若指标有界就由同一大片的截取矛盾。

对递增并 $S_\beta=\bigcup_{\alpha\in C\cap\beta}\operatorname{ran}v_{\alpha\beta}$ 用[两个共尾度的选择](MS_STACK_ALIGN.md)。当 $\alpha$ 足够大时，像中含有共尾多片。取 $\alpha>b$，则每个 $\xi<b$ 以及 $J_b$ 中每个对象都固定。由截取知全部片均在像中。取 $\alpha$ 同时为 $F$ 的生成元的极限及 $R$ 的基数。它的外部共尾度无需受限。记
$$
 T_\xi=v_{\alpha\beta}^{-1}(T^\beta_\xi)
       =F\cap\big([\alpha]^{<\omega}\times J_\xi^R\big). \tag{1}
$$
等号由固定低测试以及 $\alpha$ 以下坐标给出。

## 2　为何早一条行的行号恰好为 $\lambda_\alpha$

由初段条件，$F\upharpoonright\alpha$ 的平凡补全 $G$ 出现在 $R$ 上。因为 $\alpha$ 为生成元极限，它是非 Z 型自然截点，又是 $R$ 的基数，不能落在一次超幂的备选项。记 $l=\operatorname{lh}G$。两者在 $d$ 的低测试上一致，且
$$
 J_l^R=H_{\alpha^+}^{U_G},\qquad
 S_\beta=H_{\beta^+}^{U_F}
$$
按相应超幂的被动基数层理解。我们比较 $J_l^R$ 与 $S_\alpha=J_{\lambda_\alpha}^R$ 的 $\alpha$ 子集。

若 $A\subseteq\alpha$ 属于 $J_l^R$，在 $U_G$ 中用 $a\subset\alpha$、小函数 $f\in J_b$ 表示。每个 $\delta<\alpha$ 的成员判定都使用由 $f$ 算出的低测试和 $a\cup\{\delta\}$，见[第三型小函数表示](MS_FIRST_COLLAPSE.md)。这些测试只依赖 $\delta$ 在有限支撑内的相对位置，故同一 $T_\xi$ 即可。由式 (1) 这片在 $S_\alpha$ 中，有界分离给 $A\in S_\alpha$。

反过来，若 $A\subseteq\alpha$ 属于 $S_\alpha$，给 $v_{\alpha\beta}(A)$ 在 $U_F$ 中取一份小函数表示，取 $\xi$ 容纳对应的全部低测试。在 $S_\beta$ 上可以只用
$$
 v_{\alpha\beta}(A),\quad f,\quad T^\beta_\xi,\quad\beta
$$
断言存在有限支撑使得所有 $\delta<\beta$ 的成员测试都正确。这里不用把 $F$ 整体放进 $S_\beta$。由初等性把存在式拉回，得一份用 $T_\xi$ 的同类表示。$G$ 在 $\alpha$ 下的全部这些测试恰为 $T_\xi$，所以 $A=i_G(f)(a)\cap\alpha$ 对相应支撑 $a$ 成立，故 $A\in J_l^R$。

两个被动段都以 $\alpha$ 为最大基数，且每个较小序数都有 $\alpha$ 上子集的良序码。任一此类码的序型又严格低于相应段高。对 $J_l^R$ 用超幂中的后继基数性。对 $S_\alpha$，若有一个码的序型达到段高，它在 $S_\beta$ 的像由那里的超幂给出序型及同构，拉回即矛盾。于是两段高度都是这些序型的上确界，故
$$
 l=\lambda_\alpha,\qquad G=E^R_{\lambda_\alpha}. \tag{2}
$$
这一步不能只从 $\alpha$ 是自然截点就宣布其行号等于壳的高度。

## 3　压低一个下标即可确定整行

对每个上述 $\beta$ 选择一处 $\alpha<\beta$。用 Fodor 固定 $\alpha$，保留平稳集 $A'$。式 (2) 给出同一个 $G$，故临界点 $d$ 及其后继 $b$ 也相同，式 (1) 中各 $T_\xi$ 均由 $G$ 确定。在 $S$ 上令
$$
 T_\xi^\infty=\pi_\alpha(T_\xi)=\pi_\beta(T^\beta_\xi)
 \quad(\beta\in A'),\qquad
 F^\infty_{\rm low}=\bigcup_{d<\xi<b}T_\xi^\infty .
$$
各片已在上方给出 $\Omega$ 以下的全部有限支撑。它们在共同测试上相符，直接由 $\pi_\alpha$ 对截取等式的初等性得到。

取原壳链，必要时附上同一连续枚举所给的另一条链，使在 club 多个 $\beta$ 有 $Y_\beta\cap S=X_\beta\cap S$，且 $Y_\beta$ 包含 $S$、片序列及其并。理由是 $S$ 在此反设下由不到 $\Omega$ 个大小为 $\Omega$ 的标记穷尽，故有一张 $\Omega$ 长枚举，两条链可都含此枚举，或在共同闭点相互包含早先的截面。

在 $A'$ 与此 club 的交上，$Y_\beta$ 将 $(S,F^\infty_{\rm low})$ 坍成 $(S_\beta,F^\beta\upharpoonright\beta)$。每个 $\xi<b$ 都固定，原像片恰是式 (1) 的上方片。由第三型平凡补全的定义，这是整只 $P_\beta$ 的一份原始载体编码。于是上方相同定义成立，给出被动层恰为 $S$ 的活动前鼠 $Q$，$\nu(F^Q)=\Omega$，$\rho_0(Q)=\Omega$。这里把编码到活动结构的恢复作为给定集合上的运算，在足够高的 $H_\Theta$ 一同判断，使用 [Steel 2.11](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=15) 的压扁与恢复。健全性逐次反射。任意可数源进入 $Q$ 的初等图，其像已逐点落在某个这样的位置，合成坍塌得到进入 $P_\beta$ 的图，故 $Q$ 可数可迭代。

这与堆栈无末项矛盾。结合[普通次数](MS_STACK_ALIGN.md)排除 $\operatorname{cf}^V(\operatorname{ht}S)<\Omega$。对 $x<\operatorname{ht}S$、$\operatorname{cf}^V x=\tau$，其内部共尾度不超过 $\Omega$。若等于 $\Omega$ 则外部共尾度也是 $\Omega$，不合。若低于 $\Omega$，用[禁止共尾度经过核心的计算](MS_THICK_TRANSFER.md) 排除 $R$ 上的总行。这样取得 JS 4.19 所需的强厚集，仍以前篇 §3 的未吸收行反证及其构造前提为限。
