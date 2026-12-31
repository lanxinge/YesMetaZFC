# 每行都能稳定读出，合并之后却失去类选择

**把夹子的稳定性当作筛选条件。** 先取一个由单个类生成的完整模型 $\mathcal N$。只保留落在某个稳定单生成子模型中的类。这里的稳定指存在一种表示，任意足够远的有限翻转都不改变它生成的类域，见[定义](SwitchingRows.zh.md)。

在下面的例子里，筛选后的全体恰好构成一个 $\mathsf{KM}$ 模型。每个集合长度的依赖类选择都成立，完整类选择却失败。没有最大的稳定单生成子模型，甚至没有极大的一个。反方向看，所有稳定单生成上界的交仍然是 $\mathcal N$，却没有最小的稳定单生成上界。

这是纸面候选证明。类域的等式与选择失败的直接见证不依赖[前稿](NonstationarySupports.tex)的正向选择定理。$\mathsf{KM}$ 部分用该稿第 6 页的理解论证。这里计算的是同一上端内的类域包含关系。

## 1　一行配一个控制位

在[原来的树](TailSupports.zh.md)上，按旧双射把坐标排成控制位 $c_\alpha$ 和数据位 $d_{\alpha,j,\xi}$，其中 $\alpha,\xi<\kappa$，$j<2$。每行有两条长为 $\kappa$ 的数据列。令

$$
 a_\alpha=x(c_\alpha),\qquad
 u_{\alpha,\xi}=x(d_{\alpha,a_\alpha,\xi}),\qquad
 v_{\alpha,\xi}=x(d_{\alpha,1-a_\alpha,\xi}).
$$

只公开控制和已选列，$\mathcal N=\mathcal D(a,u)$。与[前史换边](SwitchingRows.zh.md)的区别是，一次控制翻转只交换一行，但这一行有无界多个数据位。

先进入 $V[a]$，用 $a$ 将数据重排为 $(u,v)$。这里任意旧坐标双射都能使用。具体地，用原节点在所需的新初段上的限制形成重排树。同一新初段只涉及有界多个旧位置，反向也成立。取同时对双射和逆映射封闭的闭无界多个高度，新旧树在这些高度上重标号同构。控制与数据两树的乘积分解见[这里](StableEnvelopes.zh.md)。故在 $V[a]$ 中，数据仍由满足链条件的有限修改相干树给出。此后说的旧支撑均相对于 $V[a]$。

把 $u$ 或 $v$ 的支撑视为 $\kappa\times\kappa$ 的子集，按任一固定双射展平。有界等价于大小小于 $\kappa$。对 $R$ 记 $R_\alpha=\{\xi:(\alpha,\xi)\in R\}$。考虑理想

$$
 J=\{R:\{\alpha:R_\alpha\text{ 无界}\}\text{ 有界}\}.
$$

它容许有界多行整行读取，其余每行只读有界多位。设

$$
 \mathcal W=\bigcup_{R\in J}\mathcal D(a,u\upharpoonright R).
$$

## 2　筛选的结果恰好是 $\mathcal W$

**上界。** 取任意稳定单生成类域 $\mathcal D(w)\subseteq\mathcal N$。取实际条件迫使 $w$ 等于从 $(a,u)$ 读取的一个地参数定义。选 $\delta<\kappa$，使所有 $\alpha\ge\delta$ 的控制位都在这个条件及稳定起点以后。这样的 $\delta$ 存在，因为有界多个旧位置只涉及有界多个行号。

对每个 $\alpha\ge\delta$，单翻 $c_\alpha$。此后同一地定义仍成立，稳定性保证 $\mathcal D(w)$ 不变。故它同时包含于 $\mathcal N$ 和把第 $\alpha$ 行改读 $v$ 的模型。控制列的单点变化不影响其生成的模型。两者的交恰好删掉该行数据，由[坐标交公式](TailSupports.zh.md)可知。再对 $\alpha\ge\delta$ 一起取交，得到的恰是每个这样行上的支撑都有界的类域。于是 $\mathcal D(w)\subseteq\mathcal W$。

**下界。** 给 $R\in J$，取 $\delta$ 覆盖所有整行例外。在 $V[a]$ 为其余各行取截止函数。控制树满足 $\kappa$ 链条件，所以在原 $V$ 中有函数 $h:\kappa\to\kappa$ 逐项盖住这些截止点。理由是逐项取决定值的极大反链，再界住其小于 $\kappa$ 个可能值。置

$$
 K_{\delta,h}=\{(\alpha,\xi):\alpha<\delta\ \text{或}\ \xi<h(\alpha)\}.
$$

由 $R\subseteq K_{\delta,h}$ 且 $R\in V[a]$，有 $\mathcal D(a,u\upharpoonright R)\subseteq\mathcal D(a,u\upharpoonright K_{\delta,h})$。右侧稳定。把稳定起点放在所有早期控制位之后，此后一次有限翻转只会动到有限个晚期控制位和有限个数据位，因此只改变有界多个输出位。它甚至可由[固定分块](BlockReadings.zh.md)生成。于是

$$
 \boxed{\displaystyle
 \mathcal W=\bigcup\{\mathcal D(w):\mathcal D(w)\subseteq\mathcal N,\
                              \mathcal D(w)\text{ 稳定}\}.}
$$

一个稳定子模型在上界证明中已经漏掉每个足够晚的整行。任取这样的行，把实际选中的一条旧坐标列加入它。该列作为固定坐标投影本身稳定，两个稳定生成元配对仍稳定，且都包含在 $\mathcal N$ 内。因此甚至没有极大的稳定单生成子模型。

## 3　哪一项选择会失败

$J$ 含所有有界集且对少于 $\kappa$ 项的并封闭，直接用正则性。由[中间模型稿第 6 页](NonstationarySupports.tex)得 $\mathsf{KM}$。对于每个 $\eta<\kappa$，在外部为 $\eta$ 项各选支撑和地码。它们的序列仍在 $V[a]$，因为数据树不加短序列。支撑的并属于 $J$，故这一列值能用一个类编码。逐步递归时每个短历史和最终结果都能这样编码，所以每个集合长度的依赖类选择成立。

**完整类选择的失败有一份具体题单。** 在 $V[a]$ 给出逐行投影树 $(T_\alpha:\alpha<\kappa)$，以一份地类编码。每行单独有一条枝 $u_{\alpha,\cdot}$ 在 $\mathcal W$ 中。假设一个类同时给出所有行的枝。它有一份 $R\in J$ 的支撑，取一行 $\alpha$ 使 $R_\alpha$ 有界。该行的回答与真实行只差有限位，用旧参数改回就能恢复整行，与单点翻转判准矛盾。于是完整类选择以及全序数依赖类选择均失败。原来的 $\mathcal N$ 和参加并运算的每个单生成模型都具备这两种选择。

## 4　从上面逼近又怎样

对每个地参数 $\delta,h$，构造上界

$$
 \mathcal H_{\delta,h}=
 \mathcal D(a,u,v\upharpoonright((\kappa\times\kappa)\setminus K_{\delta,h})).
$$

采用如下等价表示来验证稳定性。在 $K_{\delta,h}$ 上存已选位，在外面按原左右次序存两位，再存控制列。这样远处一次控制翻转只改动该行有界多个单选输出。故这些上界也都可由固定分块生成。

$K_{\delta,h}$ 在 $J$ 中共尾，且 $J^\perp$ 只有小于 $\kappa$ 的集。事实上，若一个大集合在某行无界，取该整行即可打中无界多点。否则该大集合本身就在 $J$ 中。因此[坐标交公式](TailSupports.zh.md)给出

$$
 \bigcap_{\delta,h}\mathcal H_{\delta,h}=\mathcal N.
$$

所有稳定单生成上界的交也就是 $\mathcal N$。若存在最小的一个，它只能等于 $\mathcal N$，而第 2 节已经表明 $\mathcal N$ 不稳定。以上并、交两项计算，收紧到仅准固定分块的单生成观察者时也都不变。

## 5　两个实验为什么不同

[前史换边](SwitchingRows.zh.md)让一次干预同时波及此后全部行。稳定下界有最大者，稳定上界有最小者。这里则能把每次干预隔离在单独一行。一个稳定观察者可以保留任意指定的整行，但不能同时保留无界多条整行。两种例子合在一起说明，研究有限修改时还要记录不同修改所影响的区域怎样重叠。

把干预区域改为互相重叠的集合后，见[一般判准](InterventionRegions.zh.md)。
