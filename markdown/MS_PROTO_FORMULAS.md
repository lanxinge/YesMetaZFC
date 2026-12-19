# 同一张低函数表上的两种公式

本篇只给[原鼠凝聚](MS_PROTO_CONDENSATION.md)、[强性判定](MS_DIVISOR_TESTS.md)和[闭点](MS_DOMAIN_CLOSURE.md)使用的换算。对照 [Schimmerling–Zeman，简称 SZ，2.7–2.16](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=37)。把一个给定的原鼠还原成普通段，以及从普通段认出插值后的新原鼠，使用的方向相反。下文把两次都要用的计算写在一起。

## 1　实际发生的两个实例

记 $R$ 为 $\vartheta$ 的坍缩段，$c$ 是它在 $\vartheta$ 以下的最大基数。$r_i(X)=\omega\rho^i_X$。在以下两处有
$$
 r_{n+1}(R)=c<r_n(R),\qquad
 j:R\longrightarrow L=\operatorname{Ult}_*(R,F),\qquad
 \lambda=j(c),\quad r=j(p_R).
$$

* 已给除子时，$L=N_\tau$，$j$ 是[小段篇](MS_DIVISOR_HULL.md)的逆坍塌，$c$ 是该篇的 $\delta$。
* 凝聚以前，取[原鼠凝聚篇](MS_PROTO_CONDENSATION.md)式 (5) 已证明良基的商 $L=\bar N$，$R$ 为该篇式 (3) 的实际初段。此时还未使用 $\bar N$ 是真实序列上的段。

两处 $j$ 都在第 $n$ 型共尾并保持该型一级公式，且 $\lambda<r_n(L)$。令 $\nu=(\lambda^+)^L$，必要时取高度。低商为 $J_\nu$，记 $M=(J_\nu,F)$，$\operatorname{dom}F=\mathcal P(c)\cap J_\vartheta$。这里 $F(X)=j(X)$。原鼠的 $\vartheta$ 严格小于 $(c^+)^M$，且 $\vartheta<\kappa\le\lambda$。第一项用 $R$ 是坍缩段，第二项用 $c<\kappa$ 和 $\kappa$ 在 $W$ 为极限基数。两种实例中 $R$ 皆可在 $M$ 里用参数 $\vartheta$ 取出，它就是 $\vartheta$ 首次被坍缩以前的带行段。检验一个这样的段只需出示它、下一层及一份坍缩见证，并在段内检查基数性。

**插值实例的低商。** 第一处 $J_\nu$ 的识别见[小段篇式 (5)](MS_DIVISOR_HULL.md)。第二处在求投射以前就能认出同一段。若 $r_n(R)=\vartheta$，$j$ 在该型共尾，每个 $J_\nu$ 的元素都落在某个 $j(u)$ 中，$u\in J_\vartheta$，取 $c$ 长枚举即可。若 $\vartheta<r_n(R)$，则 $j(\vartheta)=\nu$，把任一星号代表的值限制到 $J_\vartheta$，越界处补零。该代表的函数图在 $c\times J_\vartheta$ 上由第 $n$ 型的有界测试切出，因为正次数只用了较低型的好函数。此积属于 $H_R^n$，故切出的图在 $R$ 中，再由 $\vartheta$ 的后继性回到 $J_\vartheta$。于是到 $\nu$ 的星号商与相干性给出的粗商相同，不用假设新商已经是原序列上的段。

取值时用固定序数配对。$f:c\to c$ 或 $f:c\to\mathcal P(c)$ 表示以 $c$ 的子集编码的表。$F(f)(v)$ 表在解码后的像函数上以 $\lambda$ 以下有限元组 $v$ 求值。即使 $F$ 没有测量 $M$ 的所有 $c$ 子集，只要 $f\in J_\vartheta$，整个计算就有定义。

## 2　将 $L$ 的一次成功译到 $M$

对 $v$ 为 $\lambda$ 以下有限元组的情形，取一条第 $n$ 型一级问题
$$
 L\models\exists z^n\,D(z,r,v).
$$
由 $j$ 的分型共尾性，正例的见证可限在某个 $j(u)$，$u\in H_R^n$。把参数 $v$ 的位置留空，在 $R$ 中形成
$$
 X_u=\{t<c:R\models\exists z\in u\ D(z,p_R,t)\}.
$$
这里 $t$ 编码与 $v$ 同长的低元组。核是第 $n$ 型有界式，$c<r_n(R)$，故 $X_u\in R$，由可接受性 $X_u\in J_\vartheta$。传递这份表的定义式得
$$
 L\models\exists z^n\,D(z,r,v)
 \quad\Longleftrightarrow\quad
 \exists u\in H_R^n\quad \langle v\rangle\in F(X_u).
 \tag{1}
$$
右边在 $M$ 上为一级存在式。用 $\vartheta$ 取出 $R$，对该集合结构取有限级标准参数和各型域，给出式中的表及顶行函数值，余下核对在所给集合上进行。对固定的 $n$ 和公式只需固定的有限次计算。在首次求投射或最小参数时，可出示整个候选结构的集合满足计算，以其内部的参数和层作界。这里没有把 $M$ 自己的真值关系用作参数。

若允许 $L$ 的其它有限参数，分别取名字 $j(f)(a)$，以公式号及定义参数给出好函数。将有限多个支撑并入 $v$，在制表时用相应的点态有界测试。所用好函数的定义次数低于 $n$，零次时用 $R$ 内的函数图，故 [SZ 第 13–14 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=13) 的分型 Łoś 计算仍给出 $R$ 内的低表。新增参数是 $M$ 的有限多个元素。只在比较投射时允许这样任取参数。

## 3　反向换算必须能判断否定的顶行原子式

考虑 $M$ 上以 $v$ 为参数的一级存在式，$v$ 仍取自 $\lambda$ 以下。低商图 $j$ 在 $J_\vartheta$ 上的限制以常值像覆盖 $J_\nu$ 中任意给定的集合界。给一次成功计算，取足够高的 $\eta<\vartheta$，使 $J_{j(\eta)}$ 含见证、自由实参和有界矩阵可能查到的全部元素。取 $e\in J_\vartheta$，以 $c$ 枚举 $J_\eta$ 中的全部 $c$ 子集。可先增大 $\eta$ 使该族非空。则在这份像层中，顶谓词的图正好由下表截出，
$$
 \{(j(e)(i)\cap c,\ j(e)(i)):i<c\}. \tag{2}
$$
正向，若 $F(X)=Y$ 且 $Y\in J_{j(\eta)}$，则 $j(X)\in j(J_\eta)$，故 $X\in J_\eta$。反向，$i<c$ 被固定，所以 $j(e)(i)=j(e(i))$，与 $c$ 相交得到 $e(i)$。这也给出否定原子式的正确答案。若误将 $i$ 的范围放大到 $\lambda$，就会加入不一定来自低输入的行。

在 $L$ 中寻找这样的像层和枚举。$R$ 由 $c$ 以下输入及 $p_R$ 在第 $n+1$ 级生成，故 $j(\eta),j(e)$ 都能写成 $h_L(u,r)$，$u<c$。反过来，每个成功的这种值都来自 $R$，因为 $j$ 保持并反射该型的成功。可先固定 $u_0<c$ 使 $h_L(u_0,r)=\lambda$。要求找到的层号小于 $\nu$，且枚举以 $\lambda$ 为定义域并恰好枚举该层的 $\lambda$ 子集。该要求只需核对层的构造及给定集合上的有界公式。实际检查时取 $\lambda$ 长满射到该层作证，故不需要把 $\nu$ 当作参数。沿 $j$ 反射就知所取原像的确是式 (2) 所需的低枚举。由此
$$
 M\models\varphi(v)
 \quad\Longleftrightarrow\quad
 L\models\varphi^\uparrow(r,c,u_0,v),
 \tag{3}
$$
其中 $\varphi^\uparrow$ 为第 $n$ 型一级式。像层、枚举和它们的有限编码都在该型域内，因为有 $\lambda$ 大小的传递包络且 $\lambda<r_n(L)$。对 $M$ 中任一其它参数先以低商项表示，用 $R$ 的求值码取得函数像，再代入支撑即可。式 (3) 的辅助序数 $c,u_0$ 都小于 $\kappa$。

## 4　一张低函数怎样给出整个集合

给 $x<\lambda$ 或 $x\subseteq\lambda$，设它在 $L$ 中由 $r,v$ 以一个第 $n$ 型一级公式唯一给出。由[小段篇式 (2)](MS_DIVISOR_HULL.md)的有界计算，有
$$
 x=F(f)(v),\qquad f\in J_\vartheta.
 \tag{4}
$$
对集合输出在同一见证界中统一测试每个成员，再将二元关系按行切成函数。对序数输出直接测试等号。反向给定 $f$，它在 $R$ 中由 $p_R$ 及某个 $i<c$ 算出。故 $x$ 在 $L$ 中可由 $r,v,i$ 一级给出。这里 $f$ 是表自身的名字，所以一个固定的 $f$ 可同时转交整个子集。

**若所选行就是全顶行。** 此时 $M=L$，$r$ 空，$n=0$，$\vartheta=(c^+)^M$。不再寻找 $R$。若 $x$ 是 $M$ 的一级单值结果，可将其写成 $F(f)(v,c)$，如下证明。用 $i:J_\vartheta\to J_\nu$ 表低商图。像式 (2) 一样，取 $\eta,e$，使一次成功已在带实际顶行限制的 $J_{i(\eta)}$ 中发生。对 $b<c$，在 $J_\eta$ 上配上关系
$$
 G_b=\{(e(j)\cap b,e(j)):j<b\}\cap(J_\eta)^2 .
$$
对每个输入 $(w,b)$ 在这个集合结构上找相应输出。取唯一的 $\alpha<c$ 或唯一的 $c$ 子集，缺失或不唯一时用默认值。求值只对固定公式及给定集合进行，所得函数 $f$ 在 $J_\vartheta$ 内。在像侧取 $b=c$，正好恢复式 (2) 的限制，故在 $v,c$ 处取到 $x$。即使某个较早界会漏掉成功，定义中选的是已含本次成功的一个界。反向计算只需在 $M$ 中读 $F(f)$。这给 [SZ 2.14](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=42) 在此处的附加低参数。

## 5　投射与标准参数按什么次序比较

回到 §1 的两个实例。在 $M,L$ 中，$\lambda$ 以下各序数的全部已有子集相同，因为 $J_\nu$ 是相应的被动基数截面。式 (1) 与 (3) 对任意参数的版本双向传递低序数上的缺失集合。因此只要一边的相应投射是 $\kappa\le\lambda$，就有
$$
 r_1(M)=r_{n+1}(L)=\kappa .
 \tag{5}
$$
这里也允许投射等于 $\lambda$。同一被动截面仍含 $L$ 中全部 $\lambda$ 子集。

已知 $L=N_\tau$ 时，$r=p_L\setminus\lambda$ 是除子的定义。反向用于[原鼠凝聚篇式 (5)](MS_PROTO_CONDENSATION.md)时，先用刚得到的 $r_{n+1}(L)=\kappa$，向实际目标段用 Zeman 9.3.2 的第一结论，得 $L$ 弱可迭代且坚实。没有使用需要健全性的凝聚分类。此时 $L$ 由 $\lambda$ 和 $r$ 在第 $n+1$ 级生成，因为 $R$ 由 $c,p_R$ 生成，星号代表只另需 $\lambda$ 以下支撑。$p_R$ 各坐标的标准坚实性见证经 $j$ 送出都是相应的广义见证。由 [SZ 1.1](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=10)，仍有 $r=p_L\setminus\lambda$。

在 $M$ 中，$J_\vartheta$ 的元素可用 $\vartheta$ 以下序数编号。把传递闭包编成 $c$ 上的关系，用 $F$ 取值后按像关系坍塌，得到各常值像。再在 $\lambda$ 以下支撑求值，便得全体 $M$。这些计算都有一级成功图，所以 $p_M\subseteq\lambda$。对任意有限 $s\subseteq\lambda$，式 (1)、(3) 说明
$$
 s\in P_M^1\qquad\Longleftrightarrow\qquad r\cup s\in P_L^{n+1}.
$$
额外需要的 $\vartheta$ 或 $c,u_0$ 都低于 $\kappa$。消去低参数时把它们并入变动的输入。如果新表是层内集合，对该组固定低参数切片即得原缺失集合，矛盾。两边取最小参数便得
$$
 p_L=r\cup p_M .
$$
若 $M$ 健全，先将 $\lambda$ 以下各序数的定义按式 (3) 送入 $L$，再用 $L$ 在 $\lambda,r$ 上的生成性。若 $L$ 健全，用式 (1) 对单值求值逐个读出 $\lambda$ 以下各序数，再用 $M$ 在 $\lambda$ 以下的生成性。前一方向先得到 $L$ 在 $\kappa$ 以上健全，这已经足以在 $\sigma>\kappa$ 处用普通凝聚。后一方向给出 $M$ 的一级健全性。

**给 $M$ 的坚实性见证。** 在后一方向，给 $\alpha\in p_M$，有 $\kappa\le\alpha<\lambda$。$L$ 在 $\alpha$ 处的标准见证给出以 $\alpha$ 以下序数和 $p_L\setminus(\alpha+1)$ 为参数的第 $n$ 型一级真值。用式 (3) 对统一一级公式取一份截面，即得 $M$ 中以 $\alpha$ 以下序数和 $p_M\setminus(\alpha+1)$ 为参数的一级理论码。这份码是 $L$ 的集合，大小在 $\lambda$ 以下，故在 $J_\lambda$。$\lambda$ 为低商中不可达基数，该层可作良基坍塌。用理论码判断有限 Skolem 项的成功、等号、隶属和谓词，再取成功项商的坍塌，就得到 $M$ 在 $\alpha$ 处的标准见证。上方参数若为高对象，用项的编号取其原像。这样只构造插值真正用到的那些见证，不需完整的两类见证一一对应定理。
