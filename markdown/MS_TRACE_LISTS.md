# Mitchell–Steel 弱方阵　从一次因子分解重算所有早期截面

**目的。** 对 MAD 论文引理 7.2，提升情形可以只处理序列上的实际扩张子。在一个积点固定后，用对应的中间超幂、一个有限参数列和三个小序数重算该处之前的全部 club 截面。于是无需先把任意参数对的提升推广成下一轮仍可迭代使用的规则。

这是针对宽度上界 $\kappa$ 的纸面推导。记 [Schimmerling，1997 年预印本](https://arxiv.org/pdf/math/9702205) 为 S。S 明确在 Lemma 1.16 前指出宽度 $\kappa$ 已足以在该处停下。这里尝试把截面计数再提前到 Lemma 1.11。保留的精细结构输入见 §2。此法不输出单元素行，也没有重建 Jensen–Steel 的核心模型。对原文引理 9.3，仍见[方阵篇](MS_SQUARE.md)。

## 1　使用哪个宇宙

取 Jensen–Steel 给出的 $K_*$，只在 $(\kappa^+)^{K_*}=(\kappa^+)^V$ 已经由弱覆盖确定之后上推列表。以下直至 §6，基数、幂集和共尾度均在构造方阵的 $K_*=L[\vec E]$ 中计算。构造中的 $W$ 是一次扩张子超幂，另行用上标区分。按 S 的约定，$J_\xi$ 的下标是所用前鼠段的序数高度，与 [Dodd–Jensen 文档](DJ_COVERING.md)的宏层号不同。

**正则情形可立即处理。** 即便 $\kappa$ 在 $V$ 中奇异，它也可能在 $K_*$ 中正则。若在 $K_*$ 中正则，GCH 给出 $\kappa^{<\kappa}=\kappa$。确实，对 $0<\rho<\kappa$，任何 $\rho\to\kappa$ 函数都有界。固定一个界 $\alpha<\kappa$，函数数至多 $2^{\max(\omega,|\alpha|,\rho)}\le\kappa$，再对界取并。对每个极限 $\nu<\kappa^+$ 选一条序型为 $\operatorname{cf}\nu$ 的 club。每个真截面大小小于 $\kappa$，故在任一 $\xi<\kappa^+$ 处可能的真截面数至多 $\kappa$。给每行收集这些积点截面并加上自身选出的 club 即得弱方阵。

下设 $\kappa$ 在 $K_*$ 中奇异。固定一张 $c:\operatorname{cf}\kappa\to\kappa$ 的共尾图。它在 $H_{\kappa^+}^{K_*}$ 中，因可接受性在某个 $J_\zeta$、$\zeta<\kappa^+$ 中。将下面的大指标 club 截到 $\zeta$ 之后。这项安排使得与 $K_*$ 在大指标以下一致的超幂也看得见 $\kappa$ 的奇异性。

## 2　要从前鼠理论取得的事实

使用 [S 第 4–8 页](https://arxiv.org/pdf/math/9702205#page=4)。$\Gamma_\alpha$ 由 $\alpha$ 的局部后继组成，即 $J_\delta$ 认为 $\alpha$ 是最大基数的极限层号 $\delta$。$\beta(\delta)$ 是第一个使 $J_{\beta(\delta)+1}$ 含 $\alpha$ 到 $\delta$ 的满射的前驱号。$N(\delta)$ 是首次投射至 $\alpha$ 之前的编码结构。若 $J_\delta$ 是第三型，使用未压扁的 $J_\delta$。取 $\Gamma$ 为 $\Gamma_\kappa$ 的足够晚的尾段，并作 §1 的截断。要用的输入分为三类。

1. **分类。** 对 $\nu\in\operatorname{acc}(\Gamma)$，壳情形已有相容的 $B_{\rm hull}(\nu)$。平凡情形有 $\operatorname{cf}\nu=\omega$。余下是提升情形，$\beta=\beta(\nu)$，$F=E_\beta$ 的 Dodd 投射序数为 $\kappa$，临界点为 $\mu<\kappa$，有限 Dodd 参数为 $s$。$\mu$ 是极限基数，$\mu^+<\kappa$。$F$ 对整个 $K_*$ 给出良基超幂 $j:K_*\to W$，且由相容性 $W$ 与 $K_*$ 的被动层在 $\beta$ 以下相同。高指标上临界点属于 S 的 $SC$，所需的截断只越过 $\kappa$ 个有界集合的上界。
2. **实际因子图。** 对 $\Gamma_\mu$ 的某个尾段中的每个 $\delta$，有
   $$
   i_\delta:N(\delta)\longrightarrow Q_\delta
       =\operatorname{Ult}(N(\delta),F\!\upharpoonright(\kappa\cup s)),
   \qquad k_\delta:Q_\delta\longrightarrow j(N(\delta)).
   $$
   $i_\delta$ 固定 $\mu$ 以下序数，为共尾 $\Sigma_1$ 图。$N(\delta)$ 由 $\mu$ 和有限的第一标准参数作 $\Sigma_1$ 壳生成。$k_\delta i_\delta=j\!\upharpoonright N(\delta)$，且
   $$
   k_\delta([a\cup s,f])=j(f)(a\cup s),\qquad
   \lambda_\delta=(\kappa^+)^{Q_\delta}=\operatorname{crit}(k_\delta),
   \qquad \kappa<\lambda_\delta<\nu,\quad\lambda_\delta\in\Gamma .
   \tag{2.1}
   $$
   这里 $a\in[\kappa]^{<\omega}$，$s$ 按递减参数或其对应有限集使用。可以通过添置不用的变量把支撑补到包含整个 $s$。$s$ 各坐标均在 $k_\delta$ 的像中。参见 [S Lemma 1.1(1)–(7)](https://arxiv.org/pdf/math/9702205#page=8) 和该文第 17 页对 $i_\delta$ 的使用。没有要求 $k_\delta$ 对所有公式初等。
3. **中间结构的数目。** 固定 $\xi=\lambda_\delta$ 时，$Q_\delta$ 属于 S Definition 1.10 和 [Lemma 1.11](https://arxiv.org/pdf/math/9702205#page=20) 的 $\mathcal M(\xi)$。以下只用 $|\mathcal M(\xi)|\le\kappa$。普通情形由 1.1(7) 辨认，例外的第三型须用 [Lemma 1.4](https://arxiv.org/pdf/math/9702205#page=13) 的补全与缩放。每个实际 $Q_\delta$ 大小至多 $\kappa$，因为 $\kappa$ 个有限支撑乘以至多 $\mu$ 个源函数足以表示其成员。这里用 $|N(\delta)|\le\mu$，它由 $\mu$ 和有限参数的可数项生成得到。

第三项是本路线仍需的困难部分。若允许每个 $\xi$ 上出现任意大小为 $\kappa$ 的传递结构，可能的结构数并不受 $\kappa$ 限制。S 第 4 页已指出旧文 Lemma 4.3 的错误，第 12–13 页说明第三型情形中 $Q_\delta$ 甚至可能不满足最后一个扩张子的初段条件。不能直接对它套用通常的前鼠凝聚。

## 3　基本 club 的一种计算

只固定一个实际的 $F$。以下给出对应于 S Lemma 1.16(a) 在此特例中的计算。若直接采用该特例的连续共尾结论，也可由 §4 的第二种读法证明截面计数。

### 3.1　把值限制到 $\mu$

有 $\nu=(\kappa^+)^W$。事实上 $\beta$ 是 $W$ 中在 $F$ 的自然长度之后的相应后继基数，特别是 $\beta$ 是 $W$ 的基数且 $\beta>\kappa$。每个 $\kappa<\alpha<\nu$ 已在 $J_\nu$ 内被压到 $\kappa$，这些图也在 $W$ 中。若 $\nu<\beta$ 且 $W$ 内有一张 $\kappa\to\nu$ 的满射，其遗传大小小于 $\beta$。由 $W$ 的可接受性和 $\beta$ 以下的一致性，该图已在 $J_\beta$，违背 $\beta(\nu)$ 的定义。若 $\nu=\beta$，由 $\beta$ 的基数性直接得出。同样 $c\in W$。短扩张子的生成坐标在 $j(\mu)$ 以下，故 $\kappa=\tau(F)\le j(\mu)$。$\mu$ 带全测度，在 $K_*$ 中正则，故 $j(\mu)$ 在 $W$ 中正则，不能等于 $\kappa$。由此
$$
 \kappa<\nu\le j(\mu).
 \tag{3.1}
$$

对 $\delta\in\Gamma_\mu$ 写
$$
 X_\delta=\{j(f)(a\cup s): a\in[\kappa]^{<\omega},\
       f\in J_\delta,\quad f:[\mu]^{|a\cup s|}\to\mu\}.
 \tag{3.2}
$$
有限集按递增序列读。先证
$$
 X_\delta=\operatorname{ran}(k_\delta)\cap j(\mu).
 \tag{3.3}
$$
$J_\delta\subseteq |N(\delta)|$，因为首次投射到 $\mu$ 的前一级仍有高度至少 $\delta$，第三型按专门约定取层。故左边包含于右边。若一个代表在右边有值，逐个输入把非 $\mu$ 中序数的输出换为 $0$。这是层内有界运算，在指定支撑处值不变。

这样得到的图属于 $J_\delta$。为说明这一点，固定在 $J_\delta$ 中已有的 $\mu$ 的有限元编码。可同时对可数多个元数把尾段移后。将图编成一个 $\mu$ 子集。若该子集在 $J_{\beta(\delta)}$ 中而不在 $J_\delta$ 中，取它首次出现的 $J_{\gamma+1}$。可接受性在这一层给出从 $\mu$ 覆盖 $\gamma$ 的枚举，因 $\gamma\ge\delta$，该层就能把 $\delta$ 压至 $\mu$，与 $\gamma+1\le\beta(\delta)$ 矛盾。编码结构的载体是这个前驱层的初段，第三型时图本来就在 $J_\delta$。解码只用有界操作。于是得到反包含。

### 3.2　为什么在 $\nu$ 以下没有空洞

取 $K_*$ 中的一张表 $p$，对 $\alpha,\rho<\mu$、$0<\rho$、$\alpha$ 为无限基数且 $|\rho|\le\alpha$ 时，$t\mapsto p(\alpha,\rho,t)$ 在 $t<\alpha$ 上满射到 $\rho$。其余位置给默认值。该表的遗传大小为 $\mu$，故出现在 $J_{\mu^+}$。取一份表示 $\kappa=j(f_0)(a_0\cup s)$。它存在，因为 $s$ 与 $\kappa$ 一起生成此超幂，且由 (3.1) 可将 $f_0$ 的值截到 $\mu$。把尾段起点提高到使 $p,f_0$ 同时在 $J_\delta$ 中。

若 $\rho\in X_\delta\cap\nu$ 且 $\alpha<\rho$，在 $W$ 中由 $\nu=(\kappa^+)^W$ 取 $t<\kappa$ 使 $j(p)(\kappa,\rho,t)=\alpha$。合并 $a_0$、表示 $\rho$ 的支撑及坐标 $t$，再并入 $s$。先投影各自原坐标，后按 $p$ 作一次函数复合，所得函数在 $J_\delta$ 中。于是 $\alpha\in X_\delta$。因此 $X_\delta\cap\nu$ 是序数。

由 (2.1)，$k_\delta$ 的像包含每个小于 $\lambda_\delta$ 的序数，但不含 $\lambda_\delta$。后一断言由保序性及 $k_\delta(\lambda_\delta)>\lambda_\delta$ 给出。结合 (3.3) 和初段性，
$$
 X_\delta\cap\nu=\lambda_\delta .
 \tag{3.4}
$$
这一步不要求 $k_\delta$ 满射到整个 $j(N(\delta))$。

### 3.3　连续共尾

在上述共同尾段 $\Delta_\nu$ 上，$J_\delta$ 随 $\delta$ 增长，在极限点取并。式 (3.2) 中每个值只需要一个函数和一个有限支撑，故式 (3.4) 给出连续非降性。对任意 $\alpha<\nu$，取其 $j(f)(a\cup s)$ 表示，再截断到值在 $\mu$ 的函数。该图遗传大小至多 $\mu$，故在某个 $J_\delta$ 中。因此 $\alpha<\lambda_\delta$。于是
$$
 B(\nu)=\{\lambda_\delta:\delta\in\Delta_\nu\}
$$
为 $\nu$ 上包含在 $\Gamma$ 中的 club，序型至多 $\mu^+\le\kappa$。不需要先证明严格递增。对一个积点 $\xi$，取第一次达到或超过 $\xi$ 的 $\delta$。若是孤立指标，先前值有最大元，不可能在 $\xi$ 中共尾。故 $\delta$ 是域积点，连续性给出 $\lambda_\delta=\xi$，且所有更早指标的值均严格小于 $\xi$。

## 4　一个积点上的所有更早计算

固定 $\xi\in\operatorname{acc}B(\nu)$，令 $\delta$ 为 §3.3 的首次指标，$Q=Q_\delta$。记 $b=k_\delta^{-1}[s]$ 为有限坐标列，$q=i_\delta[p_1(N(\delta))]$。在 $Q$ 中作未坍塌的壳
$$
 H=\operatorname{Hull}^{Q}_1(\mu\cup q).
$$
若使用扩充语言，结构常数随该结构给出。这里把 $\mu$ 以下每个序数放进壳，**不把整个 $\kappa$ 放入**。

**引理 4.1。** $H=\operatorname{ran}(i_\delta)$。

**证明。** $N(\delta)$ 中每一点由第一标准参数与有限多个 $\mu$ 以下的序数经 $\Sigma_1$ 选值生成。$i_\delta$ 固定这些序数，并与选值交换，故每个像点在 $H$ 中。反向，$\mu\cup q$ 已包含于像。对像中有限参数的一次成功选值，存在性由 $\Sigma_1$ 反射传回，规范取值由其图的保持传出。因此像对全部该级操作闭合，得另一包含。此处只用已给定的参数前段 $q$，无需在 $Q$ 中证明它是**最长**的合格前段。$\square$

取 $H$ 的传递坍塌，记其逆为 $i$。由引理恰有 $i=i_\delta$，故 $i$ 能由 $(Q,\mu,q)$ 恢复。现在对 $\epsilon\in\Delta_\nu\cap\delta$ 计算
$$
 T_\epsilon=\{i(f)(a\cup b): a\in[\kappa]^{<\omega},\
       f\in J_\epsilon,\quad f:[\mu]^{|a\cup b|}\to\mu\}\cap\xi .
 \tag{4.1}
$$

**引理 4.2。** $T_\epsilon=\lambda_\epsilon$。

**证明。** $J_\epsilon\subseteq J_\delta\subseteq |N(\delta)|$。因 $\operatorname{crit}(k_\delta)=\xi>\kappa$，它逐点固定 $a$，并把 $b$ 送到 $s$。有界函数求值和因子等式给出
$$
 k_\delta(i(f)(a\cup b))=j(f)(a\cup s).
$$
右端小于 $\xi$ 当且仅当左端未施加 $k_\delta$ 之前的值小于 $\xi$，在此情形两值相同。于是 $T_\epsilon=X_\epsilon\cap\xi$。因 $\lambda_\epsilon<\xi<\nu$，由 (3.4) 得 $T_\epsilon=\lambda_\epsilon$。$\square$

**第二种读法。** 若直接从 S 取实际扩张子的 (2.1) 与连续共尾结论，可以完全省去 §3.1–3.2 的无空洞证明。只须使 $|N(\epsilon)|\subseteq J_\delta$ 对所取的每个 $\epsilon<\delta$ 成立。这里 $|N|$ 表示载体。具体做法是对每个 $\mu$ 统一固定一个 club $E_\mu\subseteq\mu^+$。对每个 $\epsilon\in\Gamma_\mu$，$N(\epsilon)$ 的遗传大小至多 $\mu$，故可取 $a(\epsilon)<\mu^+$ 把该载体放入 $J_{a(\epsilon)}$。取闭于 $a$ 的 $E_\mu$，所有提升行同时把指标域截到 $E_\mu$，仍为 club。新指标域的积点处仍有相同的连续性。

在式 (4.1) 中遍历 **$N(\epsilon)$ 里原超幂的全部合法代表函数**，无须将值限制到 $\mu$，只保留算出的小于 $\xi$ 的序数。得到
$$
 T'_\epsilon=\operatorname{ran}(k_\epsilon)\cap\xi .
$$
确实，对每个这样的函数，上面的因子等式不变。右侧的所有像点也由这些代表给出。$\lambda_\epsilon<\xi$ 是第一个不在这个集合内的序数，所以
$$
 \lambda_\epsilon=\min(\xi\setminus T'_\epsilon).
 \tag{4.2}
$$
此读法只要求最低遗漏点，允许 $\lambda_\epsilon$ 上面还有别的像点。若表达式原有支撑只用 $s$ 的子列，遍历所有子列及 $b$ 的对应子列即可。共同的 $E_\mu$ 由 $\mu$ 确定，未引入逐行的任意 club 参数。两种读法可任选其一。

## 5　宽度计算

对每个 $\mu$ 固定全体 $\Gamma_\mu$ 的枚举，若使用第二种读法则先与 $E_\mu$ 相交。每一行的 $\Delta_\nu$ 只需记录该序列尾段的起点 $d$。不取任意依赖于 $F$ 的稀疏子列。由式 (4.1) 或 (4.2)，
$$
 B(\nu)\cap\xi
   =\{\lambda_\epsilon:\epsilon\in\Gamma_\mu,\ d\le\epsilon<\delta\}
$$
可由
$$
 (\xi,\kappa;\ \mu,\delta,d,\ Q,\ b,q)
 \tag{5.1}
$$
重算。若使用第二种读法，右边的指标再限制在 $E_\mu$ 中。前三个变动序数均小于 $\kappa$，因为 $\mu^+<\kappa$。对固定 $\xi,\kappa$，$Q$ 的选择至多 $\kappa$ 种，每个 $Q$ 上的有限参数列 $b,q$ 也至多 $\kappa$ 种。因此
$$
 \left|\{B(\nu)\cap\xi:\nu\text{ 为提升行},\
                   \xi\in\operatorname{acc}B(\nu)\}\right|
 \le\kappa .
$$
计算在整个 $K_*$ 内做，$J_\epsilon$、$N(\epsilon)$、$\Gamma_\mu$ 取固定层级的实际对象，未要求 $Q$ 自己识别所有较短的 $\epsilon$。尤其没有把任意一个从 $N(\delta)$ 到 $Q$ 的函数当作待计数的参数。那样将产生 $\kappa^\mu$ 的错误上界。

## 6　从基本行到 MAD 列表

在 $\operatorname{acc}(\Gamma)$ 上，提升行取上述 $B(\nu)$，壳行取 $B_{\rm hull}(\nu)$，平凡行取 $\Gamma\cap\nu$ 中一条严格递增的共尾 $\omega$ 列。由壳行相容性，它们在一个固定积点最多增加一项。平凡行没有内部积点。把各行自身和所有上方基本行的积点截面合在一起，即给出非空、宽度至多 $\kappa$ 的列表。截面再截断等于直接截断，故已经完全相容。由[方阵篇 §3.1](MS_SQUARE.md)沿 $\Gamma$ 的递增枚举拉回到整个 $\kappa^+$，再传到 $V$。

**省下和留下的证明。** 计数允许保留 $\mu$、$q$、$b$、$\delta$ 和起点 $d$，因此无需从 $Q$ 自身恢复唯一的 switching 指标，也不用把每条截面认作一次新的合格提升并继续证明它满足 S 1.12–1.16 的全部条件。第一种读法独立计算基本行，第二种读法沿用 S 1.16(a) 的实际扩张子特例。两者都需要 §2 的壳行与平凡行、实际超幂的投射与凝聚，以及 1.4 对第三型的修正。它们没有把这些输入变成 Lean 中随时可用的实例。本文也不据此声称宽度可以压到一。
