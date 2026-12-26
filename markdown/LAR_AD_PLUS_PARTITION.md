# 在单谓词 AD 模型中直接得到所需的弱分割基数

[第二个证明](LAR_AD_PLUS_BASIS.md) · [编码引理 D1](LAR_AD_PLUS_TRANSFER.md#3-所需的-moschovakis-编码引理) · [序数博弈 O](LAR_AD_PLUS_ORDINAL.md)

本篇给出技术篇 O 所需的分割输入。经典的更强结论是 AD 下强分割基数在 $\Theta$ 中共尾，见 [Larson 定理 3.18](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=10)。这里仅处理实际用到的单谓词模型和严格较短的指数。博弈部分沿用 [Martin 的编码论证，见 Jackson 定义 2.30 和定理 2.31](https://sites.math.unt.edu/~sjackson/papers/strad_27.pdf#page=36)。下面直接建立本次需要的编码、有界性和齐次集，不调用强分割基数的共尾定理。

**定理 K。** 在 $\mathrm{ZF}+\mathrm{AD}+V=L(F,B)$ 中，$B=\omega^\omega$，$F\subseteq B$。给定 $\omega\le\mu<\Theta$，存在不可数正则基数 $\rho$ 使
$$
            \mu<\rho<\Theta,\qquad
            \forall\alpha<\rho\quad \rho\longrightarrow(\rho)^\alpha_2 .
            \tag{K}
$$
给定 $\mu$ 后只取一次满射 $p:B\twoheadrightarrow\mu$。下文都在这个 AD 模型内工作。全篇不使用 AD⁺、序数博弈的决定性、尺度或任何形式的 $\mathcal P(B)$ 的良序。

## 1. 保留每行至少一个见证的编码

**引理 K1。** 固定 $\pi:B\twoheadrightarrow\nu$，$0<\nu$。存在按 $c\in B$ 编号的关系 $H_c\subseteq\nu\times B$，使对任意每行非空的 $R\subseteq\nu\times B$，有
$$
                       H_c\subseteq R,\qquad\operatorname{dom} H_c=\nu
                       \tag{K1}
$$
对某个 $c$ 成立。$H_c$ 的解码只用 $\pi,c$ 和实数、自然数上的有界量词，固定的实数列交织也按实数读取。

**证明。** 用[下传篇第 3 节](LAR_AD_PLUS_TRANSFER.md#3-所需的-moschovakis-编码引理)中的 $Q$ 和通用关系 $U$，把两个实数 $(z,y)$ 交织成一个输入。令
$$
                 H_c(\xi,y)\ \longleftrightarrow\
                 \exists z\in B\, [\pi(z)=\xi\land U(c,(z,y))].
$$
此次“长度 $\beta$ 的正确码”是指 $H_c\subseteq R$ 且 $\operatorname{dom}H_c=\beta$。同一长度的正确码不必给出同一子关系。并集仍是 $R$ 的子关系，且长度为各长度的上确界。空码存在，后继步只需添一对值和一个序数代表。

若有最小的缺失长度 $\sigma\le\nu$，它是非零极限。运行 D1 的递增编码博弈，合法指正确且长度小于 $\sigma$。若第一方胜，对所有输入取其应答所给关系的并，得到长度 $\sigma$ 的正确码。若第二方以 $\tau$ 胜，仍用 (D2) 的截面代入得到
$$
             U_{q_x}=\bigcup_{\pi(z)<\pi(x)} U_{\tau(q_z)} .
$$
从 $U_c$ 到 $H_c$ 的读取与任意并交换。因此按 $\pi(x)<\sigma$ 归纳，$H_{q_x}$ 是 $R$ 的子关系，定义域为一个长度至少 $\pi(x)$ 的初段。它不能达到 $\sigma$，否则已有正确码。故 $\tau(q_x)$ 正确且长度更大。对所有 $\pi(x)<\sigma$ 取应答之并又得到缺失长度。并的代码仍由 (D1) 的实数投影和单次秩比较产生。两种胜策都矛盾。$\square$

这里不宣称 $H_c$ 是函数。接下来将用它给同一个序数提供多个都正确的代表。

## 2. 以首次成功的层高给实数编号

固定传递种子 $S=\operatorname{TC}(\{F,B,\omega,p,\mu\})$，用
$$
 L_0=S,\qquad L_{\xi+1}=\operatorname{Def}(L_\xi),\qquad
 L_\eta=\bigcup_{\xi<\eta} L_\xi\quad(\eta\text{ 非零极限})
$$
作相对构造。这里 $\operatorname{Def}$ 允许该集合结构内的有限参数。各层传递递增，后继层包含前一层这个集合以及前一层的序数高度。并类等于全模型。确实它包含 $F,B$，由相对构造的最小性已经包含 $L(F,B)$，反向包含直接成立。本篇只用这套层的并和出现时间，不将其逐层编号与主稿的 Jensen 层等同。

### 2.1 固定的证书约定

称一份集合资料“可由实参数给出”，若存在固定的 $\Sigma_1$ 公式，允许参数 $S,F,B,\omega,p,\mu$ 和有限个实数，唯一指定这份资料。公式写作存在一份集合证书、随后只作有界检查。辅助证书本身无需唯一。此类资料可有限合并、代入，并可对给定集合按有界条件作分离。检查分离结果 $W$ 时只需核实 $W$ 是给定集合的子集及逐点的双向条件。

以下操作可以这样记录。

1. 截至指定序数的一整段 $L_\xi$。证书列出各层、各层的全体有限赋值以及满足表。有限赋值逐长度从空列开始，每步核对所有旧列与一个域元素的连接，并反查没有多余列。满足表对全部公式及赋值逐项检验原子、联结词和量词递归。公式码和有限语法运算在 $\omega$ 上检查。后继层逐份公式和参数找对应的定义子集，逐个成员反查确有这种表示。极限核对并集。检验中的量词都可限制到给定集合，归纳给出层和表的唯一性。
2. 一个给定良序的序型及秩图。提供序数、保序双射并检查两端覆盖即可。对序数子集直接用原次序。
3. 一批有见证的存在断言。若已知 $\forall x\in D\,\exists w\,\varphi(x,w)$，$\varphi$ 有界，ZF 的收集给出一个集合 $Z$，可改写为 $\exists Z\,\forall x\in D\,\exists w\in Z\,\varphi(x,w)$。各行可以保留许多见证。若需从证书的某一栏读取序数，可以把这一栏连同所用的有序对图都显式列在 $Z$ 的传递包中。

尤其不存在“先求得全宇宙的真值表”这一步。对一个集合层的语法检查和对全宇宙无界量词的真值判断应严格区分。

### 2.2 部分函数 $t$

用实数编码任务，采用互不混淆的标签。

* 两种直接任务分别输出 $p(x)$ 和 $\mu$。因而所有 $\xi\le\mu$ 都被输出。
* 搜索任务给出一个有界公式 $\varphi$ 的语法码以及有限实参数。问是否存在集合证书 $w$ 使 $\varphi(w,S,F,B,\omega,p,\mu,\vec x)$ 成立。在第一处含有 $S$ 及全部参数且含有适当 $w$ 的层 $L_\xi$ 停止，输出该层的序数高度 $\mathrm{Ord}\cap L_\xi$。不存在见证或格式无效则没有输出。

记输出为 $t(r)$。所有实参数都是 $B$ 的元素，$S$ 自身从 $L_1$ 开始就在层中。由于有界矩阵对传递层绝对，搜索成功恰好表示存在断言为真。图 $t(r)=d$ 是 $\Sigma_1$ 关系，给出截至首次成功层的整段证书即可，较早各层失败只需用这些集合的满足关系检验。直接输出也有有界判定。通过分离取成功域，再用替换取值域，定义
$$
              D=\operatorname{ran}t,\qquad \rho=\operatorname{otp}(D),
              \qquad v(r)=\operatorname{otp}(D\cap t(r)).
              \tag{K2}
$$
$v$ 只在 $t$ 成功时定义。$[0,\mu]\subseteq D$ 给出 $\mu<\rho$。用零填充无效码，$v$ 给出实数到 $\rho$ 的满射，故 $\rho<\Theta$。

### 2.3 初段表和有界性

**引理 K2。** 每个 $\zeta<\rho$ 和整张表
$$
             V_\zeta=\{(r,\xi): v(r)=\xi\le\zeta\}
$$
都可由实参数给出。本篇暂以 $V_\zeta$ 记部分函数图，与累积层级无关。

**证明。** 取 $r_0$ 使 $v(r_0)=\zeta$。当 $t(r_0)\le\mu$，只读直接任务即可，因为搜索任务输出的层高严格大于 $\mu$。否则由 $r_0$ 的首次成功证书给出最后一层 $L_\alpha$。各后继层包含上一层的序数高度，所以层高严格递增。于是输出不超过 $t(r_0)$ 的搜索任务恰好是到 $L_\alpha$ 为止已成功的任务。

在 $B$ 上用同一批满足表检查所有任务在这段层中的首次成功时间，加上直接输出，便得到 $D\cap(t(r_0)+1)$ 及对应任务图。用第 2.1 节的良序证书给这部分输出编号，得到 $\zeta$ 和 $V_\zeta$。这一过程没有在公式中预设整个 $D$ 或 $\rho$ 可以由实参数给出。$\square$

因此对 $0<\nu<\rho$，存在一份可由实参数给出的满射 $\pi_\nu:B\twoheadrightarrow\nu$。把 $V_\nu$ 读到的严格小于 $\nu$ 的值原样输出，其他输入输出零。以下的 $\pi_\nu$ 仅在固定 $\nu$ 后选取。

**引理 K3。** 设 $P$ 是可由实参数给出的集合，$G\subseteq P\times B$ 也可由实参数给出。若
$$
               \forall z\in P\ \exists y\in B\quad
                    G(z,y)\land t(y)\downarrow,
$$
则有 $\varepsilon<\rho$，使每行都有一个这样的 $y$ 满足 $v(y)<\varepsilon$。空域时直接取零。

**证明。** 把给出 $P,G$ 的证书，与如下要求一起写成一个搜索任务。存在一个集合 $Z$，对每个 $z\in P$，$Z$ 中有一份带 $y,d$ 的完整证书，满足 $G(z,y)$ 且 $t(y)=d$。对 $t(y)=d$ 用第 2.2 节固定的有界证书检查，收集保证这个任务为真。它所需的有限个实参数合成一个实数。关键是该任务要求的仅是**每行有一份已验证的成功记录**，没有把 $t$ 的全图当作参数。

取这一任务首次成功的层 $L_\beta$，令 $d_*=\mathrm{Ord}\cap L_\beta$。该任务本身有输出，故 $d_*\in D$。其证书和记录的 $Z$ 均在 $L_\beta$ 内。由传递性，所用的每个 $d$ 也在该层，故 $d<d_*$。取 $\varepsilon=\operatorname{otp}(D\cap d_*)<\rho$，就有相应的 $v(y)<\varepsilon$。这证明了统一界。$\square$

这个步骤不会循环。关于 $t(y)=d$ 的证书仅核验**集合层中**给定语法码的满足表。把这项检查写入另一个任务时，只需写入一个固定有界的证书检查公式。

## 3. 正则性

若有共尾 $f:\nu\to\rho$，$0<\nu<\rho$，取 $\pi_\nu$ 并对关系
$$
                      R(\xi,y)\quad\longleftrightarrow\quad v(y)=f(\xi)
$$
应用 K1。每行均非空。所得 $H_c$ 可由实参数给出，因为只用 $\pi_\nu,c$ 及第 1 节的有界解码。它不再需要 $f$ 作为参数。对 $P=\nu$、$G=H_c$ 使用 K3，每行保留的任一值都必须等于 $f(\xi)$，故 $f$ 有严格小于 $\rho$ 的共同上界，矛盾。

由 $D$ 的搜索定义，它没有最大元。给定 $d=t(r)$，要求提供这次成功记录的任务所输出的层高严格超过 $d$。因此 $\rho$ 是极限序数。没有较小序数到它的共尾函数，故为正则基数。又 $\rho>\mu\ge\omega$，它不可数。

## 4. 任意较短函数的实数代码

固定 $0<\lambda_0<\rho$ 和第 2.3 节的 $\pi_{\lambda_0}$。对 K1 的关系 $H_c$ 定义部分函数
$$
         f_c(\xi)=\min\{v(y):H_c(\xi,y)\land t(y)\downarrow\},
         \qquad \xi<\lambda_0 .
         \tag{K3}
$$
空行取未定义。有两个性质。

1. 每个函数 $f:\lambda_0\to\rho$ 都等于某个 $f_c$。与第 3 节一样对等值关系用 K1 即可。
2. 设 $a:B\to B$ 为连续函数，$\xi<\lambda_0,\ \zeta<\rho$，令
   $$
       P_{\xi,\zeta}=\{c:\forall \xi'\le\xi\
                    (f_c(\xi')\downarrow\ \land\ f_c(\xi')\le\zeta)\}.
   $$
   若 $f_{a(c)}(\xi)$ 对每个 $c\in P_{\xi,\zeta}$ 都有定义，则
   $$
       \sup\{f_{a(c)}(\xi):c\in P_{\xi,\zeta}\}<\rho .
       \tag{K4}
   $$

证明第 2 项。$P_{\xi,\zeta}$ 可由实参数给出。只需对每个 $\xi'\le\xi$ 在 $H_c$ 的该行找到一个 $y$，使 $(y,\nu)\in V_\zeta$ 对某个 $\nu\le\zeta$ 成立。这里 $\xi,\zeta$ 和初段表都由 K2 给出。函数 $a$ 也可从实数码恢复。于是 $G(c,y)\iff c\in P_{\xi,\zeta}\land H_{a(c)}(\xi,y)$ 可由实参数给出。假设正好保证可用 K3。每行只要有一个有界值，(K3) 的最小值自然受界，得 (K4)。

## 5. 由决定性取齐次集

固定 $0<\alpha<\rho$ 及染色 $P:[\rho]^\alpha\to 2$。取 $\lambda_0=\omega\cdot\alpha<\rho$。双方交替写自然数，合成两个实数 $x,y$。按 (K3) 解码。

* 有未定义的位置时，先出错的一方负，同时首次出错约定第二方胜。
* 若全部有定义，对每个 $\xi<\alpha$ 计算
  $$
       z(\xi)=\sup_{\beta<\omega\cdot(\xi+1)}
                      \max(f_x(\beta),f_y(\beta)).
  $$
  由正则性各值小于 $\rho$。若 $z$ 严格递增，按 $P(\operatorname{ran}z)$ 为零或一判第一方或第二方胜。否则约定第一方胜。

由 AD 取胜方，其应答记为 $a(c)$，$c$ 是另一方写的实数。无论胜方是先手还是后手，$a$ 都连续。若 $f_c$ 截至 $\beta$ 都有定义，胜方也必须截至 $\beta$ 都有定义，否则会在对手之前出错。因而 (K4) 对所有 $\beta<\lambda_0,\zeta<\rho$ 都适用。以该式左侧的上确界定义 $b(\beta,\zeta)$，空上确界为零。

递归取 $\rho$ 个依次分离的 $\omega$ 长块。对 $i<\rho$ 定义
$$
 \begin{aligned}
  g_{i,0}&=\left(\sup_{j<i}h_j\right)+1,\\
  g_{i,n+1}&=\sup\bigl(\{g_{i,n}+1\}
       \cup\{b(\beta,g_{i,n})+1:\beta<\lambda_0\}\bigr),\\
  h_i&=\sup_{n<\omega}g_{i,n}.
 \end{aligned}
$$
每一步由正则性仍小于 $\rho$，这些块严格递增且互相分离。$H=\{h_i:i<\rho\}$ 序型为 $\rho$。

对任意 $a_0\in[H]^\alpha$，按递增次序写成 $\langle h_{i_\xi}:\xi<\alpha\rangle$。令对手写一个码 $c$，使
$$
                 f_c(\omega\cdot\xi+n)=g_{i_\xi,n}.
$$
这种码由第 4 节第 1 项存在。对 $\beta=\omega\cdot\xi+n$，此前所有对手的值均至多为 $g_{i_\xi,n}$。故由 (K4) 和递归，有
$$
             f_{a(c)}(\beta)
             \le b(\beta,g_{i_\xi,n})<g_{i_\xi,n+1}.
$$
两边合成的 $z(\xi)$ 恰为 $h_{i_\xi}$。于是该次对局按 $P(a_0)$ 判胜，$P(a_0)$ 只能是固定胜方的颜色。$a_0$ 任意，$H$ 齐次。零指数显然，定理 K 得证。$\square$

## 6. 依赖范围

在第二个证明的 $D_X=L(F,B)$ 中，先由 B5 得 AD，再令 $\mu$ 盖过两个字母表和 $\omega$，应用 K 和 O2。这一方向只使用了 D1 的整数博弈构造、相对层证书、AD 和单谓词呈示。它不以 B7、B8 或下传的 AD⁺ 结论为前提。

本证明需要指数严格小于 $\rho$，因为给 $\lambda_0$ 取实参数满射时用到了 $V_{\lambda_0}$。若直接令 $\lambda_0=\rho$，第 2.3 节没有给出这种资料。这里只取得所需的弱分割性质，未重新证明强分割共尾定理。
