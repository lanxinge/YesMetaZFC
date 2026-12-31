# 遗忘多少次会失去生成元，多少次会失去类选择

沿用[单生成观察者与支撑](TailSupports.zh.md)的假设与符号。以下是纸面推导。**范围**限于同一棵相干树和同一个上端，且交恰好等于某个地模型理想的 $\mathcal C[I]$。坐标观察者的旧族自动满足此要求。任意混合编码的交需要另行检查这一点。

| 首次可能的变化 | 所需观察者最少个数 | 达到下界的例子 |
|---|---|---|
| 交不再单生成 | $\kappa$ | 逐行擦掉泛型枝，极限仍保留逐行有界的读数 |
| 交失去完整类选择 | $\mathfrak b_\kappa^V$ | 每轮从各行擦掉一个有界初段，极限只允许集中在少于 $\kappa$ 行上的读数 |

两例都能用严格递减的单生成类域实现。第二例中类域按包含递减，代表它们的坐标集按模有界包含递减。基数和组合计算在外部地模型 $V$ 进行。类选择及全序数依赖类选择的正向结论引用[前稿定理 B](NonstationarySupports.tex)，仍待完整形式化。

[早先的可数时序实验第 4、7 节](../Bombs/TimeOrder.zh.md)已经用过按首次删除分块与无界函数族。这里沿用那项计数，增加的是任意单生成上界的细化、严格递减的实现，以及同一棵类树上的类选择解释。

## 1　为什么可以只计算地模型中的坐标族

由[细化引理和交公式](TailSupports.zh.md)，若 $\mathcal C[I]$ 是 $\lambda$ 个单生成观察者的交，将每个观察者缩成一个包含 $\mathcal C[I]$ 的坐标观察者，交仍然相同。取这些坐标集的补，就得到一族 $\mathcal A\subseteq I^\perp$。要使用交公式还需保证所取的族在地模型里。

若 $\lambda<\kappa$，力迫不加旧对象的短序列。若 $\lambda\ge\kappa$，在一个条件下迫使所选序列的值都来自 $\check{I^\perp}$。对每个位置取决定其值的极大反链。汇总全部可能值，得到大小至多 $\lambda\cdot\kappa=\lambda$ 的旧族 $\mathcal A'$。扩大该族后，交仍含 $\mathcal C[I]$，也仍被原交包含。链条件保证基数计算一致。于是非空表示所需的最少个数恰好是

$$
 \min\{|\mathcal A|:\ \emptyset\ne\mathcal A\subseteq I^\perp,\
                  \mathcal A^\perp=I,\ \mathcal A\in V\},
$$

若无表示则不取最小值。这个等式允许原观察者由扩张任意选取。细化步骤不保证保持原有的线性次序，所以下面的递减例子另行构造。

## 2　第一个临界长度

少于 $\kappa$ 个坐标集 $S_i$ 的共同模有界子集，恰为模有界包含于 $\bigcap_i S_i$ 的集合。因为少于 $\kappa$ 个有界误差的并仍有界，类域的交就是 $\mathcal C(\bigcap_i S_i)$。

反过来，在 $V$ 中取 $\kappa$ 行互不相交的无界集 $B_\xi$，并为整个 $\kappa$。设

$$
 S_\alpha=\bigcup_{\xi\ge\alpha}B_\xi,\qquad
 I_{\rm row}=\{R:\forall\xi<\kappa,\ R\cap B_\xi\text{ 有界}\}.
$$

每一步失去整个 $x_{B_\alpha}$，故类域严格递减。由正则性，逐行有界等价于和每个已删初段的交有界。因此

$$
 \bigcap_{\alpha<\kappa}\mathcal C(S_\alpha)=\mathcal C[I_{\rm row}].
$$

任给 $R\in I_{\rm row}$，在每行的 $R$ 外选一点，得到无界的旧横截集 $E$。于是 $x_E$ 仍在交中，却不在 $\mathcal C(R)$。每个候选生成元都落在某个这样的 $\mathcal C(R)$ 里，故无单一生成元。任取一个横截集也表明交严格高于地类域。

**在恰好 $\kappa$ 个观察者时，还可看清支撑形状。** 按首次被删的时间把任意 $\kappa$ 个补集 $A_i$ 分成互不相交的 $B_i=A_i\setminus\bigcup_{j<i}A_j$。正则性给出 $\{A_i:i<\kappa\}^\perp=\{B_i:i<\kappa\}^\perp$。若只有少于 $\kappa$ 个无界块，直接保留这些无界块之并的补即可。否则就是逐行有界，未被删的坐标可自由使用。把自由坐标和有界块中的点各自分配到不同无界行，每行至多添一点，完全不改变支撑条件。这是支撑理想在坐标重标号下的分类，不宣称任意重标号都是原树的自同构。

## 3　第二个临界长度的下界

令 $\mathfrak b_\kappa$ 为 $(\kappa^\kappa,\le^*)$ 中无共同最终上界的函数族的最小大小。对 $\kappa$ 个函数，令第 $\eta$ 项盖过前 $\eta+1$ 个函数在 $\eta$ 的值即可，故 $\kappa<\mathfrak b_\kappa$。

前稿定理 B 用以下地模型条件刻画完整类选择及 $\mathrm{DC}_{\mathrm{Ord}}$，

$$
 D_\kappa(I):\quad
 \forall (R_\eta:\eta<\kappa)\in I^\kappa\
    \exists R\in I\ \forall\eta<\kappa\ R_\eta\subseteq^*R.
$$

若 $I=\mathcal A^\perp$ 且 $|\mathcal A|<\mathfrak b_\kappa$，任取这样一列 $R_\eta$。对每个 $A\in\mathcal A$ 令

$$
 f_A(\eta)=\sup\{\xi+1:\xi\in R_\eta\cap A\}<\kappa .
$$

取同时最终支配这些函数的 $g$，置 $R=\bigcup_{\eta<\kappa}(R_\eta\setminus g(\eta))$。每个 $R_\eta$ 只损失有界的一段。对每个固定的 $A$，只有有界多个早期指标还可能贡献交点，而每项的交都有界。因此 $R\in I$，得 $D_\kappa(I)$。

在逐行例中甚至可直接令 $R\cap B_\xi=B_\xi\cap\bigcup_{\eta<\xi}R_\eta$。第 $\eta$ 份请求至多损失前 $\eta+1$ 行中的有界片段。这样在 $\kappa$ 次时已可失去单生成性，同时保留两种选择。

## 4　达到第二个临界长度

仍用上述分行，在 $V$ 中把每行递增枚举为 $(b_{\eta,\zeta}:\zeta<\kappa)$。取一族 $\kappa\to\kappa$ 的非递减函数 $(f_i:i<\mathfrak b_\kappa)$，关于最终严格小于递增且整体无界。具体地，从一份无界族 $(u_i)$ 出发，在第 $i$ 步取此前函数的一个共同最终上界 $v$，令

$$
 f_i(\eta)=\sup_{\nu\le\eta}\bigl(\max\{v(\nu),u_i(\nu)\}+1\bigr).
$$

取 $A_i=\{b_{\eta,\zeta}:\zeta<f_i(\eta)\}$，$S_i=\kappa\setminus A_i$。若 $i<j$，则 $A_i\setminus A_j$ 有界，而 $A_j\setminus A_i$ 在最终每行至少有一点，故 $\mathcal C(S_j)\subsetneq\mathcal C(S_i)$。

**精确计算交。** 令 $J$ 为集中在少于 $\kappa$ 行上的全部旧集所成的理想。则

$$
 \{A_i:i<\mathfrak b_\kappa\}^\perp=J=I_{\rm row}^\perp.
$$

左侧包含 $J$，因为每个 $A_i$ 逐行有界。反过来，若 $R$ 所遇的行集 $D$ 无界，对每个 $\eta\in D$ 选 $\zeta_\eta$ 使 $b_{\eta,\zeta_\eta}\in R$。令 $d(\nu)=\min(D\setminus\nu)$，$h(\nu)=\zeta_{d(\nu)}$。无界性给出某个 $i$，在无界多个 $\nu$ 上有 $f_i(\nu)>h(\nu)$。由非递减性，$f_i(d(\nu))>\zeta_{d(\nu)}$，于是 $R\cap A_i$ 无界。最后一个等号也可直接用每行取一点证明。

因此交为 $\mathcal C[J]$。各行 $B_\eta$ 都在 $J$ 中，任何 $R\in J$ 却漏掉一整行，故 $D_\kappa(J)$ 失败。类选择的具体失败见证是旧类序列 $(T_{B_\eta})_{\eta<\kappa}$。每棵投影树各自有枝。若有一个类同时编码所有枝，它属于某个 $\mathcal C(R)$，于是连漏掉的那行也能由有限修正恢复，与单点翻转矛盾。少于 $\kappa$ 项的选择仍可行，因为 $J$ 对少于 $\kappa$ 项的并封闭，且没有新增的短码序列。

## 5　回到遗忘操作

这两个理想互为正交。第一次实验删整行，剩下的限制允许跨越所有行，但每行只读有界多位。第二次实验在所有行中推进切口，剩下的限制可以读完整行，但只能集中在少于 $\kappa$ 行。第二种交恰好失去把所有行的回答装入一个类的能力。

若强求坐标集本身逐项包含递减，真正删坐标的步骤总共至多 $\kappa$ 个，同一交也能用至多 $\kappa$ 个观察者表示。因此这种操作永远不会到达第二种失败。要区分类域按包含递减与一份具体坐标表按包含递减。
