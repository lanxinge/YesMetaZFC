# 从普通核心取回第二型的两个常元

本篇与[被动核心篇](MS_PASSIVE_CORE.md)处理[索引转换](MS_INDEX_TRANSLATION.md)中真段健全性的归纳步。引理是条件式的。给定原翻译的活动真段 $A$，在本篇内已经有它在 **Zeman 普通语言**中的弱可迭代性及所有真段的健全性。获得前一项时不能预用本篇给出的健全性。增强语言的健全性由 [Fuchs 3.39–40、8.32](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheModels.pdf#page=87) 给出。

## 1　需要取回哪些参数

用 $A^+$ 表 $C_0$ 增强，$A$ 保留 Jensen 的函数式顶行 $F$，按[完整切点篇](MS_WHOLE_CUT.md)它只有 Zeman 的 A 型。$\mu=\operatorname{crit}F$，$\tau=(\mu^+)^A$。用真实序数表示投射，写 $r_n=\omega\rho^n_A$，$r=\omega\rho^\omega_A$。由[可见位置篇 §§1–2](MS_VISIBLE_PREDICATE.md)，$D$ 在活动段上有不增参数的一级翻译。有限个额外常元不改变任意带参数的投射，所以
$$
 r_n=\omega\rho^n_{A^+},\qquad P_A^*\subseteq P_{A^+}^* .
 \tag{1}
$$
第二式的方向重要。普通公式原样可用，各级变量域又没有改变，故每一级的缺失见证仍然有效。这里用 Zeman《Inner Models and Large Cardinals》1.7.7 的好参数判据。

按该书 9.2.14–15、9.3.1 及第 150 页，取普通最终核心 $\sigma:H\to A$。两者坚实，$\sigma$ 保持 $\Sigma^*$、逐点固定 $r$ 以下，并把 $p_H$ 送到 $p_A$。若 $r$ 等于高度则结论已成立。其余情形可取投射已稳定的有限级核心。若能把 $A^+$ 的额外常元放进 $\operatorname{ran}\sigma$，则由式 (1) 已结束。事实上 $p_A\in P_{A^+}^*$，由增强健全性 $p_A\in R_{A^+}^*$。从 $r\cup\{p_A\}$ 用增强好函数可得整个 $A^+$。将每个计算中的 $D$ 翻回普通公式，常元用其原像作参数，普通 $\Sigma^*$ 初等性使所有结果仍在 $\operatorname{ran}\sigma$。所以 $\sigma$ 满，$A$ 就是自身的健全核心。

$\mu$ 由顶行读出。第一型还须取 $\tau$。在函数式语言中，可由 $\mu$ 和 $\lambda=F(\mu)$ 读出 $\tau$，因为 $\tau=(\mu^+)^{J_\lambda^A}$，这里 $\lambda$ 在低商中为严格大于 $\tau$ 的不可达基数，计算在一个集合初段中进行。第三型另两个常元为 $0,\varnothing$。剩下第二型
$$
 s=\gamma+1,\qquad q_A=F\restriction\max C_A .
$$
我们将同时取得 $\gamma$ 和整个 $F\restriction\gamma$，包括这个限制本身为 Z 型的情形。

## 2　末生成元以前的整个表在 $A$ 内

由[移去遮挡行](MS_EXPOSE_SEGMENT.md)得到 $B=S(A)$ 是实际 MS 模型的健全真段。取含全部数据的可数初等原像，按该篇 §4 从真段直接取零次正规策略。对这只第二型 MS 前鼠应用 [Schlutzenberg 7.4、10.1(a)](https://arxiv.org/pdf/2011.10037#page=70)。它的最大生成元为 $\gamma$，正是 Dodd 参数的首项。相应的坚实性见证是所有严格小于 $\gamma$ 的支撑上的限制。因此在 $B$ 的载体内有这张表。这个断言可沿壳的初等图送回。

按 [Fuchs 4.1 情形 3、4.2](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheModels.pdf#page=18)，$B$ 的被动底层包含于最大延续的被动层，后者与 $A$ 有相同的集合。临界点后继以下的函数也相同。把测度问题换成功能表示，在 $A$ 内得到
$$
 F\restriction\gamma\in A .
 \tag{2}
$$
保留两种表示。小商可以直接用 $B$ 给出的**有限支撑**表 $U=\{(a,X):a\in[\gamma]^{<\omega},X\in F_a\}$。取单点支撑才得到式 (2) 的函数 $X\mapsto F(X)\cap\gamma$，参见 [Fuchs 2.2–3](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheModels.pdf#page=5)。此处不能仅凭修正初段条件取式 (2)，它可能只给出再短一级的非 Z 型部分。

**这些表都已在 $J_\lambda^{E^A}$。** 记 $D=J_\tau^{E^A}$。$\lambda$ 是 $A$ 的最大基数，$\tau\le\gamma<\lambda$。由可接受性，$D$ 包含所有用来测试的 $\mu$ 的有限幂的子集。$U$ 是 $[\gamma]^{<\omega}\times D$ 的子集，后一个集合已有大小至多 $|\gamma|^A$ 的编号，编号也可在 $\lambda$ 以下取得。把 $U$ 沿该编号编码为一个小序数的子集，再用可接受性即得 $U\in J_\lambda^{E^A}$。这一步只用 $\lambda$ 在 $A$ 中为基数。特别地，没有从 $A$ 包含一张表就直接推定某个更短的层也包含它。

## 3　普通一级标准参数的最大坐标

证明
$$
 \max p_{A,1}=\gamma. \tag{3}
$$
由 [Fuchs 3.7](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheModels.pdf#page=8) 的普通一级枚举，$r_1\le s$。它为基数，故 $r_1\le\gamma$。

先证下界。在 $A$ 中由式 (2) 取小商
$$
 L=\operatorname{Ult}_0(J_\tau^{E^A},F\restriction\gamma)
$$
及其函数式活动头。取到临界点像后继处，与 [Fuchs 3.1](https://www.math.csi.cuny.edu/~fuchs/TranslatingTheModels.pdf#page=6) 的 $[A]_\gamma$ 相同。先用 §2 的 $U$ 算有限支撑上的项、等号和隶属。最大延续中的同项给出保隶属图，所以这个关系确实良基。

说明为什么可在 $J_\lambda^{E^A}$ 内完成坍塌。$D$ 是可接受层中后继基数 $\tau$ 处的遗传大小截面。若 $\mu$ 项在 $\tau$ 中共尾，在 $D$ 的规范良序上逐项选出相应的 $\mu$ 长枚举，合成一张 $A$ 中的 $\mu\to\tau$ 满射，矛盾。因而 $D$ 满足带收集的 $\mathrm{ZFC}^-$。对给定公式及小集合域，在 $A$ 中相对化到 $D$ 取首批见证，它们的层号由正则性有界，再回到 $D$ 即可。

在 $D$ 中，$\mu$ 正则且强极限。正则性由整行嵌入 $i:D\to A_{\rm passive}$ 的临界点得出。对 $\xi<\mu$，全部 $\xi$ 子集都在 $J_\mu$ 中，故其族在 $D$。若有单射 $f:\mu\to\mathcal P(\xi)$，则 $x=i(f)(\mu)$ 是 $A$ 中的 $\xi$ 子集，已在 $D$ 中，并被 $i$ 固定。把 $x\in\operatorname{ran}i(f)$ 反射回去，得 $f(\alpha)=x$，其中 $\alpha<\mu$，与 $i(f)$ 单射矛盾。故 $i(\mu)=\lambda$ 在整商中不可达。$J_\lambda^{E^A}$ 满足 ZFC，已含 $D,U$ 及相应低序列表，可据此坍塌小商，再按常值项取其函数式活动头。这样得到的带谓词结构整个属于 $A$。

小商到 $A$ 的因子图 $k$ 固定 $\gamma$ 以下，且在**普通活动语言**中共尾、有界初等。说明后两点。底层的因子图按相同项取值。任一项由某个小函数 $f$ 及有限支撑给出，其值属于整商中小集合 $\operatorname{ran} f$ 的像，所以这些共同像共尾。为核对顶行谓词，在 $J_\tau$ 中取任一有界层的 $\mu$ 长枚举 $e$，枚举该层的 $\mu$ 子集。若小商图为 $j$，则小商顶行在这些输入上的图是
$$
 \{(j(e)(\xi)\cap\mu,j(e)(\xi)):\xi<\mu\}.
$$
因子图正把它送到大商的同类表。任意一个给定集合界里的图可在这样的表中截取。具体地，先把界放到某个共同像 $j(J_\beta)$ 里。图的输出若落在此像中，则其原输入就在 $J_\beta$ 内，由 $j$ 的初等性得出。对原序列谓词用底层因子图即可。参照 Zeman 第 282 页对完整限制的计算，这里的小商使用平凡延续，未要求 $\gamma$ 是完整切点。由共尾性得到普通一级初等。

若 $p_{A,1}\subset\gamma$，则用它在 $r_1$ 上定义的那份一级缺失集合，可由 $L$ 中同一公式在同一批低输入上的真值算出。因 $L\in A$，结果在 $A$，矛盾。这也排除了空参数。

再证上界。按同一个普通一级枚举，原先用来定义缺失集合的任意参数都能以 $s$ 以下有限个序数经单值一级计算取得。代入这次计算，得到某个完全由 $s$ 以下序数组成的一级好参数。按 Zeman 第 34 页的有限集序，若最小好参数含有大于 $\gamma$ 的坐标，就会比刚给出的参数更大。故式 (3) 成立。

## 4　从核心中的坚实性见证读回限制

由 Zeman 9.2.15 后的标准参数分层式，$p_{A,1}=p_A\setminus r_1$，相应地对 $H$ 也成立。故最大坐标 $\bar\gamma$ 满足 $\sigma(\bar\gamma)=\gamma$。$\bar\gamma$ 是 $H$ 顶行的生成元，因为一份由更小支撑作出的求值经 $\sigma$ 就反驳 $\gamma$ 的生成元性质。又 $\bar\gamma>\bar\mu$，所以 $\bar\gamma\ge(\bar\mu^+)^H$。这里用临界点及以下的支撑已生成其后继基数以下的所有点，可按 $\bar\mu$ 上良序的序型计算。

在 $H$ 内用最大坐标处的普通坚实性见证。它给出用 $\bar\gamma$ 以下各有限元组作实参的一级真值。用统一一级偏枚举对 $J_{(\bar\mu^+)^H}$ 里的 $\bar\mu$ 子集编号。编号小于 $(\bar\mu^+)^H$，所以对每个 $\beta<\bar\gamma$ 都能在这份表里查
$$
 \exists X,Y\ \bigl(X\text{ 的编号为 }i\ \land\
              \bar F(X)=Y\ \land\ \beta\in Y\bigr).
$$
输入本身用相同编号和低成员测试取回。由此得 $u=\bar F\restriction\bar\gamma\in H$。构造只需取一个集合层的编号表和真值表的有界分离，不需要对整个顶行作收集。

为同时取得 §2 的有限支撑表，在同一份一级真值中还可查 $\langle\beta_0,\ldots,\beta_{m-1}\rangle\in Y$，其中各 $\beta_j<\bar\gamma$。输入 $X$ 此时是将 $\bar\mu$ 上的 $m$ 元关系按固定序数配对编成的一元关系。输出配对由 $\bar F$ 送到临界点像处的同一运算。公式只用各 $\beta_j$ 作低实参，配对结果由公式内部的存在量给出。故不额外假设任意截点都对配对闭合。用这些答案在 $[\bar\gamma]^{<\omega}\times J_{(\bar\mu^+)^H}$ 上分离得 $\bar U\in H$。

“$u$ 以所有 $\bar\mu$ 子集为定义域，且当 $\bar F(X)=Y$ 时 $u(X)=Y\cap\bar\gamma$”为普通 $\Pi_1$ 陈述。故
$$
 \sigma(u)=F\restriction\gamma.
$$
同理 $\sigma(\bar U)=U$。可以对每个 $X,Y$ 全称要求顶行的函数值若为 $Y$，则该行在所有给定有限支撑上的答案与配对后在 $Y$ 中的成员关系相符。配对图在临界点及其像上均为集合，故仍是一级全称检验。用两张表及低结构作集合计算，找出所有 $\xi\le\gamma$ 满足 $\xi=s(F\restriction\xi)$ 且 $[A]_\xi$ 满足最小初段条件的位置。它们正是 $C_A$，因为 $s=\gamma+1$。取最大位置并限制此表，即为 $q_A$。也可将该计算相对化到前述 $J_\lambda$ 中，保证它由像中的参数唯一确定。两个常元均已取回，§1 适用。全过程不要求普通核心预先满足 Fuchs 的初段条件。
