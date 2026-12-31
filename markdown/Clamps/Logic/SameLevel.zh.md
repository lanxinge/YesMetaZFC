# 同一个真理层里，能装下多少种不同的证明系统

[本轮导读](Capacity.zh.md) · [算术中的更新定理](MixedArithmetic.zh.md) · [强度比较本身有多难](RuleIndex.zh.md)

## 1　固定底座和一条公式，只换规则允许的编号

固定 $T=[E,t]=\mathrm{Cn}(E+\mathrm{True}\,\Pi^0_t)$，$E$ 是标准可靠且可枚举的 PA 扩张，采用原始递归函数语言。$t=0$ 时可以直接取 PA。下文把**真理层**理解为能完整证明的真 $\Pi^0_j$ 句的最高层 $j$。

**定理。** 可以有效造出一条固定公式 $\lambda(i,y)$，量词秩至多 $t$，使每组标准数码实例都已在 $T$ 内。对任意 $A\subseteq\mathbb N$，在完全相同的初始理论 $T$ 上，只允许按 $i\in A$ 使用

$$
\frac{\{\,\lambda(\bar i,\bar n):n\in\mathbb N\,\}}
     {\rho_i:=\forall y\,\lambda(\bar i,y)}.
\tag{1}
$$

矩阵内部的变量、定义和常元约定均固定。令 $T_A$ 为闭包。因为前提一开始就有，重复应用没有新作用。每个系统都标准可靠，且有

$$\begin{gathered}
T_A\subseteq T_B\ \Longleftrightarrow\ A\subseteq B,\qquad
T_{A\cap B}=T_A\cap T_B,\qquad
T_{A\cup B}=\mathrm{Cn}(T_A\cup T_B),\\
\theta\in T_{\mathbb N}
\quad\Longrightarrow\quad
\exists!\,F_\theta\subseteq_{\mathrm{fin}}\mathbb N\
\forall A\subseteq\mathbb N\
(\theta\in T_A\ \longleftrightarrow\ F_\theta\subseteq A).
\end{gathered}\tag{2}
$$

交式推广至任意非空族，合并式推广至任意族（空并从底座 $T$ 开始）。在 $[T,T_{\mathbb N}]$ 这个区间内，得到幂集布尔代数的一份保任意上下确界的副本。每一个 $T_A$ 都只有同一个真理层 $t$，却有精确的图灵度公式

$$
\deg_T(T_A)=\deg_T\big(A\oplus 0^{(t+1)}\big).
\tag{3}
$$

这里 $0^{(t+1)}$ 表示第 $t+1$ 次图灵跳跃，理论用其全部定理的句码集表示。若 $A$ 任意，规则表也可任意。若只许可有效列出的规则表，仍有大量互不可比的例子，见下文第 5 节。

## 2　选择最早出现的一份证明

采用[有限真表证明谓词](Arithmetic.zh.md)。给一个待定的单自由变量公式代码 $e$，把自然数 $c$ 解码为编号 $i(c)$ 和一份候选的 $T$ 证明（含可能的真表）。令 $P(e,c)$ 表示它确实证明了代码 $e$ 的第 $i(c)$ 个数码实例。$P$ 可取为 $\Pi^0_t$，在 $t=0$ 时是原始递归检验。

令 $J(e,c)$ 表示 $P(e,c)$ 成立，且没有更小的 $b<c$ 满足 $P(e,b)$。考虑

$$
D(e,i)\equiv \neg\exists c\,\big(J(e,c)\land i(c)=i\big).
$$

这是 $\Pi^0_{t+1}$ 的。最小性部分为有界个 $\Sigma^0_t$ 检验的合取，和 $\Pi^0_t$ 的 $P$ 合取后可放入 $\Sigma^0_{t+1}$，再与最外存在量词合并。$t=0$ 时有界搜索直接可用。按[算术编码约定](Arithmetic.zh.md)，可在 PA 内固定一种 $\forall y$ 后接秩至多 $t$ 的写法。

对 $e$ 作带参数对角化，得到 $\rho(i)=\forall y\,\lambda(i,y)$，满足

$$ \mathrm{PA}\vdash\forall i\,
  \big(\rho(i)\leftrightarrow D(\ulcorner\rho\urcorner,i)\big). \tag{4}$$

保持显示秩的方法很具体。先把代码 $e$ 替换为“将自己的代码代入首位”的原始递归对角项，所得公式对首位代入自己的数码。没有增加任何量词。为求得统一的语法复杂度，先固定对 $D$ 的正规化，再作这次代入。

若有任何 $\rho_i$ 在 $T$ 可证，取最小的成功证明编号 $c$。由 (4)，$\rho_{i(c)}$ 在标准模型为假，但它有一份实际 $T$ 证明，违背标准可靠性。因此没有这样的证明，所有 $\rho_i$ 都真。每个 $\lambda(\bar i,\bar n)$ 是秩至多 $t$ 的真闭句，故 $T$ 已能证明它。最小成功编号至多一个还给出

$$ \mathrm{PA}\vdash\rho_i\lor\rho_j\quad(i\ne j). \tag{5} $$

这是刻意保留的相关性。不能让同一个模型同时否定两项。通常所说“每一种真假指派都能实现”的布尔独立性在此明确不成立。

## 3　精确地读出一条证明需要哪些开关

由 $T\nvdash\rho_i$，普通完全性给出一个 $T+\neg\rho_i$ 模型。由 (5)，它满足所有其他 $\rho_j$。所以 $T_A\vdash\rho_i$ 当且仅当 $i\in A$，立刻得到包含关系的双向反映。**即使同时给出其他所有开关，也无法替代第 $i$ 个。**

现在取 $\theta\in T_{\mathbb N}$，直接定义

$$
F_\theta=\{i:\text{存在 }M\models T+\neg\rho_i+\neg\theta\}.
\tag{6}
$$

因为 $T_{\mathbb N}$ 只在普通有限推理中调用各条合并结论，已有一个有限表 $F$ 使 $T_F\vdash\theta$。若 $i\notin F$，任何否定 $\rho_i$ 的 $T$ 模型都满足 $T_F$，故 $F_\theta\subseteq F$。

- 若 $T_A$ 证明 $\theta$，而 $F_\theta$ 中有个 $i\notin A$，则 (6) 的模型满足 $T_A$ 却否定 $\theta$，矛盾。
- 若 $T_A$ 不能证明 $\theta$，取 $T_A+\neg\theta$ 模型。它不能满足全部 $\rho_i$，也不能否定两条，故恰有一个 $i$ 被否定。它属于 $F_\theta$ 而不属于 $A$。

这证明 (2) 的唯一最小支持，任意交式也立即成立。若一条句子能从两套没有任何共同编号的系统分别推出，那么它已经能从底层理论推出。这里断言的是集合中存在一份最小依赖表，单份实际写下的证明可以冗余。

## 4　单句仍只依赖有限表，整体可以有任何更高图灵度

$T_{\mathbb N}$ 只是给 $E$ 加一个有效枚举的真句列，再加真 $\Pi^0_t$ 层。因此按[混合更新定理](MixedArithmetic.zh.md)，它和 $T$ 的可证句集合都是 $\Sigma^0_{t+1}$ 完全。所有 $T_A$ 夹在这两者之间，故也都不能证明全部真 $\Pi^0_{t+1}$ 句。

从 $T_A$ 可读出 $A$，只须问 $\rho_i$。还可读出 $0^{(t+1)}$，因为它在通用 $\Sigma^0_{t+1}$ 句上精确给出标准真值。给定 $\theta$，反向计算只需下列步骤。

1. 用 $0^{(t+1)}$ 判定 $\theta\in T_{\mathbb N}$。若否，立即回答否。
2. 若是，依次测试各个有限 $F$ 直到 $T_F\vdash\theta$。每次检验是一致的 $\Sigma^0_{t+1}$ 问题，必能找到。
3. 对每个 $i\in F$，询问 $T_{F\setminus\{i\}}\vdash\theta$ 是否成立。恰好失败的那些 $i$ 组成 $F_\theta$。再查这些编号是否全在 $A$。

故 (3) 成立。特别地，取 $A$ 的度任意高于或等于 $0^{(t+1)}$ 就得到该度。$A\mapsto T_A$ 在两个 Cantor 空间的自然编码下连续，每个输出位都只依赖于一张预先固定的有限表。这个连续性是拓扑结论，计算这张表时使用了上面的跳跃。

## 5　有效规则表

任意 $A$ 的版本把额外信息放在规则许可表里。不能据此声称一个固定可执行系统会自动产生不可计算的信息。但即使要求许可表有效可枚举，也可以在同一强度层嵌入全部可枚举集合的包含序。

更一般地，对任意 $\Sigma^0_{t+1}$ 集合 $A_e$，取

$$ i\in A_e\quad\Longleftrightarrow\quad\exists u\,R(\bar e,\bar i,u) $$

其中 $R$ 是固定的 $\Pi^0_t$ 公式。对每对 $i,u$，允许下面这条合并，完全有效地列出规则，

$$
\frac{\{R(\bar e,\bar i,\bar u)\to\lambda(\bar i,\bar n):n\in\mathbb N\}}
 {R(\bar e,\bar i,\bar u)\to\rho_i}.
$$

条件和矩阵秩至多 $t$。所有前提已在 $T$ 内。每个标准参数下 $T$ 都能判定 $R$，为真就得到 $\rho_i$，为假则整条蕴含本来就在 $T$。因此结果严格等于 $T_{A_e}$。这给出了所有 $\Sigma^0_{t+1}$ 集合按包含序的有效表示。其强度比较的复杂度见[规则表的指标问题](RuleIndex.zh.md)。

## 6　每个缺口都能指定一个位置

回到最初的“炸弹”操作，令全部编号都许可，然后只禁用第 $i$ 条。得到的理论有模型 $M_i$ 否定 $\rho_i$，同时保留所有其他条。所有标准实例 $\lambda(\bar i,\bar n)$ 仍成立，故 $M_i$ 中反驳这个全称句的 $y$ 必为非标准元素。按 (4)，它认作最早的证明编号也只能是非标准数。对每个实际编号，真表检验在 $T$ 中已经判定。

这把两个层面分开了。构造整张编号表、证明它的强度比较和计算支持都在标准元理论中完成。只有在要求展示一个普通一阶反模型时，才被迫出现一个超出所有标准数码的见证。引入非标准对象在这里是一个有精确编号的**后果**。

## 文献位置

[Hamkins 的《The modal logic of arithmetic potentialism and the universal algorithm》第 4.2 节、定理 19](https://arxiv.org/pdf/1801.04599#page=17) 介绍了 Mostowski 和 Kripke 早已得到的独立 $\Pi^0_1$ 句列，允许任意真假组合。通用算法的首个输出也自然提供互斥的事件。本文用最小证明编号直接制造“至多一处失败”的关系，再计算规则表的最小支持及图灵度。既有自指、独立句和可计算性方法不作新颖性主张。
