# 一条可数序列怎样限制选择公理

## 正规 Prikry 扩张的中间模型与长依赖选择

设 $V\models\mathsf{ZFC}$，$U\in V$ 是 $\kappa$ 上的非主正规测度，$h:\omega\to\kappa$ 是普通 Prikry 力迫的递增泛型序列。写 $H=\operatorname{ran}(h)$。考虑任意同高传递中间模型

$$
                  V\subseteq W\subseteq V[h],
                     \qquad W\models\mathsf{ZF}.
$$

**定理。** 在这些假设下，

$$
           \boxed{\quad W\models
           \big(\mathsf{DC}_{\omega_1}\longleftrightarrow\mathsf{AC}\big).\quad}
$$

记号 $\mathsf{DC}_{\omega_1}$ 允许每一手的可选集合依赖于此前的全部历史。对非空集合 $X$，若每个长 $\alpha<\omega_1$ 的 $X$ 中序列 $s$ 都有非空的下一步集合 $R(s)\subseteq X$，就要求存在 $f:\omega_1\to X$，对每个 $\alpha$ 都有 $f(\alpha)\in R(f\upharpoonright\alpha)$。这也可以用闭树表述 [5]。

**证明的关键。** 在 $W$ 内，逐次寻找与已经选过的所有点都不相交的新 Prikry 序列。若某一段可数历史阻止继续，那么这段历史已经保存了足以生成 $W$ 的资料。若每一段可数历史都能继续，长依赖选择就会给出 $\omega_1$ 条两两不交的序列。但到 $V[h]$ 中看，每一条都要占用 $H$ 的点，而 $H$ 只有可数多个点。

本篇给出《收紧夹逼》第二篇定理 9.1 的独立短证。第 1 至 4 节完成主证明，第 5 节检验长度能否缩短，第 6 节区分已知定理、这里的推论和检索范围。

## 1　在中间模型里说清楚可选对象

把序列与其递增值域相认。令

$$
 \mathcal D=
 \{d\in\mathcal P(\kappa)^W:
    \operatorname{otp}(d)=\omega,\ \sup d=\kappa,\
    (\forall X\in U)\ |d\setminus X|<\omega\}.
$$

这是 $W$ 中的一个集合。公式只需地模型集合 $U$ 及序数 $\kappa$，不要求 $H$ 在 $W$ 中，也不要求 $U$ 对新出现的子集仍是超滤。对 $W$ 中给定的 $d$，上述条件在 $W$ 和完整扩张间绝对。由 Mathias 判准，$\mathcal D$ 恰由 $W$ 拥有的、对原测度的 Prikry 泛型序列构成。其每一无限子集只要也在 $W$ 里，就仍属于 $\mathcal D$。

用三条标准输入，详见第 6 节。

**无新实数。** 完整扩张不添加 $\kappa$ 以下的有界子集 [1]。特别是三个模型的实数相同，$\omega_1$ 相同。一个序数可数，当且仅当它能用自然数上的良序编码，这一点在 ZF 中成立。

**极大性。** 在完整扩张中，每个 $d\in\mathcal D$ 都满足 $d\subseteq^*H$，即 $d\setminus H$ 有限 [1]。尤其 $d\cap H$ 无限。这里的 $H$ 在外部论证才出现。

**中间模型分类。** 对 $W$ 中任意序数集 $x$，有 $V[x]=V[c]$，其中 $c\subseteq H$，可以取 $c\in W$。具体地，$V[x]$ 是一个包含于 $W$ 的 ZFC 中间模型 [2]，对它应用 Gitik、Kanovei 和 Koepke 的定理 [3]。若 $c$ 有限，则 $x\in V$。若无限，$c$ 属于 $\mathcal D$。此处没有对 $W$ 假设选择公理。

## 1 续　为何别的泛型序列只能多出有限点

这里补证 [1] 的极大性。固定 $d\in\mathcal D$ 的递增枚举名 $\dot d$。条件 $(s,X)$ 包含已写好的有限递增初段 $s$ 和供以后取点的 $X\in U$。对每个 $n$，若同一初段的某个条件决定 $\dot d(n)=\xi$，记 $b(s,n)=\xi$。同初段的条件互相相容，故值唯一，但也可能尚未决定。

**第一道限制。** 有 $X\in U$ 使得若 $\rho\in X$ 高于 $s$ 的全部成员，则对每个 $n$ 都有 $b(s,n)\ne\rho$。只需对每个 $\beta<\kappa$ 去掉坐标不超过 $\beta$ 的所有干和所有 $n$ 给出的少于 $\kappa$ 个值，再作正规对角交。空干的值单独去掉。

**第二道限制。** 有 $Y\in U$，对高于 $s$ 的 $\rho\in Y$，

$$
             b(s{}^\frown\rho,n)=\xi<\rho
                   \ \Longrightarrow\ b(s,n)=\xi .
$$

先固定 $s,n$。若左边可能成立的点组成小集，避开它即可。否则由正规性，在测度一集上这个退后值恒为同一 $\xi$。对各 $\rho$ 选决定该值的余集，再作对角交。缩小到所得集合和恒值集的交后，任意再写一手的条件都服从相应的判决，所以同干 $s$ 已能决定这个值。最后按干的最大值对全部 $s,n$ 同时作对角交。

取 $m>0$ 使 $h$ 从 $m$ 起都在 $Y$ 内。对充分大的 $n$，有 $d(n)\in X$ 且 $d(n)>h(m-1)$。在长度至少为 $m$ 且满足 $b(s,n)=d(n)$ 的实际初段中取最短者。泛型滤遇到决定值的条件，故存在。第一道限制迫使 $d(n)$ 不高于末项，因而干长超过 $m$。若严格低于，第二道限制允许删去末项，矛盾。故 $d(n)$ 就是末项。

## 2　可数横截集为什么能生成整个模型

称 $L\in W$ 为横截集，若 $L\subseteq\kappa$ 且每个 $d\in\mathcal D$ 都与 $L$ 相交。允许空族的横截集为空。

**引理。** 若 $W$ 中有至多可数的横截集 $L$，则 $W=V[L]$。特别地，$W$ 满足选择公理。

**第一步。** 对每个 $d\in\mathcal D$，必有 $d\subseteq^*L$。否则 $d\setminus L$ 是 $W$ 中的一个无限子集，仍属于 $\mathcal D$，却避开了 $L$。

**第二步。** $V[L]$ 能够取得每个这样的 $d$。事实上，令 $\gamma=\operatorname{otp}(L)$。它在 $W$ 中至多可数，故也在 $V$ 中至多可数。$V[L]$ 用 $L$ 的递增枚举及地模型中 $\gamma$ 的可数编码，就能得到单射 $j:L\to\omega$。对任意 $a\subseteq L$ 属于完整扩张，有

$$
                  j[a]\in\mathcal P(\omega)^V,
                     \qquad a=j^{-1}[j[a]]\in V[L].
$$

取 $a=d\cap L$，再补回有限序数集 $d\setminus L\in V$，就得到 $d\in V[L]$。即使没有同时列出所有修补，也足以证明逐个包含。

**第三步。** 按上一节的分类，$W$ 的每个序数集都属于 $V[L]$。若还有遗漏，取 $x\in W\setminus V[L]$ 秩最小，记秩为 $\eta$。于是 $x\subseteq V_\eta^{V[L]}$。由于 $L$ 是序数集，$V[L]$ 满足 ZFC。取其中的双射 $b:\theta\to V_\eta^{V[L]}$。则 $b^{-1}[x]$ 是 $W$ 中的序数集，已属于 $V[L]$，故 $x$ 也属于它，矛盾。

这三步没有把 $\mathcal D$ 整体搬进 $V[L]$ 作为参数。若 $\mathcal D$ 为空，取 $L=\varnothing$ 得 $W=V$。

## 3　不交序列的树没有长枝

**反设。** 设 $W\models\neg\mathsf{AC}$。 由第 2 节，$\mathcal D$ 非空，$W$ 中任何至多可数的 $L\subseteq\kappa$ 都不可能击中 $\mathcal D$ 的全部成员。

在 $W$ 内给每段历史 $s:\alpha\to\mathcal D$，$\alpha<\omega_1$，规定

$$
        L_s=\bigcup_{\xi<\alpha}s(\xi),\qquad
        R(s)=\{d\in\mathcal D:d\cap L_s=\varnothing\}.
$$

$L_s$ 至多可数。每个 $s(\xi)$ 有唯一的递增 $\omega$ 枚举，取第 $n$ 项便得到从 $\alpha\times\omega$ 到 $L_s$ 的满射。对每个固定 $\alpha<\omega_1$，$\alpha\times\omega$ 至多可数。这里不需同时选择所有可数序数的枚举，也没有使用可数选择。由横截集引理，$R(s)$ 非空。

若 $W$ 满足 $\mathsf{DC}_{\omega_1}$，对这一条规则就会得到 $\langle d_\xi:\xi<\omega_1\rangle\in W$，其成员两两不交。

现在到 $V[h]$ 内，取

$$
                        n_\xi=\min\{n:h(n)\in d_\xi\}.
$$

极大性保证每个最小值存在。不交性保证不同 $\xi$ 取得不同下标。于是 $\xi\mapsto n_\xi$ 将 $\omega_1$ 单射到 $\omega$，矛盾。三个模型的 $\omega_1$ 相同，因此两边计算的是同一个长度。

反过来，在 $W$ 内若有选择公理，良序任意给定的动作集，每次取首个合法动作，按超限递归即得所需序列。主定理得证。

## 4　实际上只需要一项极大性原则

在固定的 $W$ 内，以下各项等价。

1. 选择公理成立。
2. $\mathsf{DC}_{\omega_1}$ 成立。
3. $\mathcal D$ 有一份按包含关系极大的两两不交子族。
4. $\mathcal D$ 有至多可数的横截集。

主定理给出前两项的等价。由选择公理可以良序 $\mathcal D$，顺次加入所有与旧成员不交的集合，得到第 3 项。

**任意不交子族在 $W$ 里已经至多可数。** 给定 $\mathcal A\in W$，$\mathcal A\subseteq\mathcal D$ 两两不交。在 $W$ 内按各成员的最小点排序，得到一份良序，记序型为 $\delta$。在 $V[h]$ 内按第 3 节的方法把 $\mathcal A$ 单射到 $\omega$。所以 $\delta<\omega_1$，回到 $W$ 中仍至多可数。若 $\mathcal A$ 极大，$\bigcup\mathcal A$ 就是横截集，按唯一的递增枚举知它至多可数。最后用第 2 节。

**树的表述。** 在选择失败时，取所有长度小于 $\omega_1$ 的两两不交序列，按末端延长排序。它在 $W$ 内对可数递增链取并封闭，因为 $\omega_1$ 在完整扩张中正则，因而在 $W$ 中也正则。它无终点，且每个节点都可延伸到任意更高的可数层。取一条与既有历史不交的序列，再把它按所需的可数长度拆成无限子列即可。但这棵树没有长 $\omega_1$ 的分支。

**原稿的下标读法。** 若有可数横截集 $L$，则 $B=\{n:h(n)\in L\}$ 是旧实数。由第 2 节 $h[B]\in V[L]$，而 $h\upharpoonright B$ 可按 $B$ 的递增顺序还原。每个在 $W$ 中可读的子序列都几乎落在 $B$ 上，故 $B$ 是原稿所需的共同上界。

## 5　可数长度为何不够

在地模型把 $\omega$ 分成无限个无限列 $C_n$，令

$$
        I=\{A\subseteq\omega:\forall n\ |A\cap C_n|<\omega\}.
$$

记 $h_A=h\upharpoonright A$。对 $A\in I$，用 $[h_A]$ 表示所有只在有限位和 $h_A$ 不同的函数 $A\to\kappa$。保留原定义域。令

$$
          F=\langle[h_A]:A\in I\rangle,\qquad N=V(F).
$$

这里 $V(F)$ 是包含地模型和 $F$ 的最小传递 ZF 模型 [6]。每个 $A\in I$ 的 $h_A$ 都在 $N$ 里，因为相应的类是 $N$ 的元素，模型传递。

**哪些子序列能进入。** 令 $B_m=\bigcup_{n\ge m}C_n$。在 $V[h_{B_m}]$ 内，对每个 $A\in I$ 只要在 $A\setminus B_m$ 上补零，再取所有有限修改，就能统一做出 $F$。所以 $N\subseteq V[h_{B_m}]$ 对全部 $m$ 成立。若 $h_D\in N$ 且 $D$ 无限，对后一个模型使用极大性，得 $D\subseteq^* B_m$。故 $D\in I$。

**选择失败。** 若 $N$ 满足选择，由分类定理它会形如 $V[h_D]$，其中 $D\in I$。在地模型从每列 $C_n\setminus D$ 各取一点，形成无限 $A\in I$。$h_A\in N$，而 $A$ 与 $D$ 不交，违背极大性。若 $D$ 有限，$N=V$ 也不可能，因为 $N$ 中已有新的共尾序列。

**可数上界。** 对地模型内任一列 $A_i\in I$，令 $B\cap C_n=\bigcup_{i\le n}(A_i\cap C_n)$，则 $B\in I$ 且每个 $A_i\subseteq^*B$。下一页用这个构造在 $N$ 内得到普通依赖选择。

## 5 续　把全部有限取舍放在一棵可数树上

**统一表示。** 对 $N$ 中任一集合 $X$，有一份可用地模型良序排列的代码表，使每个元素可写成 $t(F,d)$，其中 $d\in[h_A]$，$A\in I$。理由是 $V(F)$ 的相对可构造层表示 [6]。取一个容纳 $X$ 的层，带有限参数的定义沿构造层向下展开为有限树。地模型参数和层号纳入代码。除 $F$ 外的其他叶子只需有限多份子序列及其有限修改。将其定义域取并，再把限制和有限修改纳入代码，即得所述形式。求值可用固定集合层的满足关系在 $N$ 内完成。

**在完整扩张中预备。** 设 $R\in N$ 是非空 $X$ 上的处处可延续关系。以给定起点为根，对每个 $s\in\omega^{<\omega}$ 在节点上放 $x_s$。选一个 $A_s\in I$，使某个合法后继能经 $[h_{A_s}]$ 内的参数表示。对每个 $m$，把实际的 $h_{A_s}$ 在小于 $m$ 的位置改填零，得到 $u_{s,m}$。按固定地模型良序遍历有限修补和代码，取第一个给出合法后继的值放在 $s{}^\frown m$。每个 $m$ 都能成功，因修补遍历整个类。

**在 $N$ 中重走。** 只取下标表 $\langle A_s:s\in\omega^{<\omega}\rangle$。它由一个实数编码，故在地模型。按上页构造取共同模有限上界 $B\in I$。在 $N$ 中使用一份 $h_B$，到 $s$ 时选最小 $m$ 使 $A_s\setminus m\subseteq B$。对前面填零，后面限制 $h_B$，恰得到 $u_{s,m}$。用同一良序重算后继，再进 $s{}^\frown m$。有限归纳保证每步都能继续，递归本身在 $N$ 内完成。

所以 $N\models\mathsf{DC}+\neg\mathsf{AC}$。外部树只为证明路线可行。没有将其中的整列对象当作 $N$ 的参数。

## 6　文献归属与可复核位置

**结论的归属。** 截至 2026 年 12 月 27 日，在本次核对的论文、预印本和公开讨论中，未找到明确把该等价式写给所有正规 Prikry 扩张的传递 ZF 中间模型的出处。主证明是已有结构定理的一个短推论。以下将用到的输入和最接近的前作分别标明。检索不能判定首次发现时间。

[1] T. Benhamou，[Prikry Forcing and Tree Prikry Forcing of Various Filters，第 14 页](https://arxiv.org/pdf/1801.04424#page=14)。推论 3.15 给出无新有界子集，定理 3.17 给出 Mathias 判准。[第 18 页](https://arxiv.org/pdf/1801.04424#page=18) 的推论 3.23 是本文用的极大性事实，定理 3.25 明列中间模型的 ZFC 假设。

[2] S. Grigorieff，[Intermediate Submodels and Generic Extensions in Set Theory](https://people.math.wisc.edu/~awmille1/old/m873-03/grigor.pdf#page=13)，1975 年，第 458 页，2.14 命题 1、定理 2。若 $x$ 是序数集，$V[x]$ 可由地模型完备子代数的泛型生成，因此满足 ZFC。只有这一步之后才使用中间模型分类。

[3] M. Gitik、V. Kanovei、P. Koepke，[Intermediate models of Prikry generic extensions](https://www.math.tau.ac.il/~gitik/spr-kn.pdf#page=1)，2010 年 3 月 3 日稿，定理 1。将 ZFC 中间模型表示为一条子序列的扩张。本文不对任意可能无法良序的集合调用子序列编码。

[4] T. Benhamou、M. Gitik，[Intermediate Models of Magidor–Radin Forcing, Part II](https://arxiv.org/pdf/2105.11700#page=54)，2022 年版本，注 5.1。明确讨论普通 Prikry 扩张中选择失败的 ZF 中间模型，涉及分列和有限改动。本文第 5 节另给依赖选择的检查。

## 6 续　如何看待这个推论

[5] C. Ryan-Smith，[The Hartogs–Lindenbaum spectrum of symmetric extensions](https://onlinelibrary.wiley.com/doi/full/10.1002/malq.202300047)，第 2.1.2 节。给出长依赖选择的闭树形式，区分 $\mathsf{DC}_\lambda$ 与预先编号的 $\mathsf{AC}_\lambda$。

[6] A. Karagila、J. Schilhan，[Intermediate models and Kinna–Wagner Principles](https://arxiv.org/pdf/2409.07352#page=2)，第 2 节和命题 3.7 的证明。第 5 节只使用 $V(F)$ 的相对可构造层表示。

**对应到原来的夹逼问题。** 若有一份至多可数的横截集，所有可见序列都被它模有限地控制。若没有，任何可数历史都留下了一整条新的可用序列。长依赖选择会把这项逐段存在提升为一条实际的 $\omega_1$ 长历史。原始泛型序列的可数性排除了这样的历史。

**为什么限制模型。** 在主证明里，极大性用来限制不交序列的个数。没有新实数保证可数横截集的任何子集都能在它生成的模型中读回。中间模型分类将对 Prikry 序列的控制推广到任意序数集。这些步骤不由一般 ZF 或长依赖选择本身保证。

**哪些事还没有核实。** 检索重点为普通正规 Prikry 力迫、ZF 中间模型、长依赖选择、Prikry 序列的极大性和不交族。没有遍查未公开讲义或通信。本稿没有独立审稿或形式化核验。第 5 节用于说明普通依赖选择的边界，主定理不依赖该例，也不依赖全体 ZF 中间模型的分类。
