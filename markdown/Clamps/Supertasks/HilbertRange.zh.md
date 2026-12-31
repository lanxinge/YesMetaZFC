# 可分 Hilbert 空间中解析完全的重排和集

[标准模型中的无穷反转](README.md) · [三段限制下的直线定理](Line.zh.md) · [前一个圆弧版本](Arc.zh.md)

**研究状态。** [Lean 总定理](../../../MathlibBridge/HilbertComplete.lean) 已在普通实 $\ell^2(\mathbb N)$ 中证明存在解析完全、非 Borel 的和集。任意置换都允许。尚未经同行评审。Chobanyan、Domínguez、Tarieladze 与 Vidal 在 2023 年[综述](https://www.mdpi.com/2075-1680/12/8/760)的例 2 之后列出可分无限维实 Hilbert 空间的若干问题，其中包括和集是否总为 Borel 集。本文的定理对这个问题给出反例。关于优先权还需要独立文献核查。下文把用到的 Kadets 二值性质也单独证明。

## 1　定理与量词

在实 Hilbert 空间 $H$ 中记

$$
\operatorname{SR}(a)=
\left\{y\in H:\exists\pi\in S_\infty\
\lim_{N\to\infty}\left\|\sum_{k<N}a_{\pi(k)}-y\right\|=0\right\}.
$$

设 $\mathcal N=\mathbb N^\mathbb N$，$w_d=2^{-d-1}$，$\rho(i)=1/(i+1)$。在 $H$ 内固定相互正交的三组单位向量 $r_d,c_d,b_d$，以及剩余的无限维正交补。记

$$
u=\sum_d w_dr_d,\qquad
J(x)=u+\sum_d w_d\rho(x(d))b_d,\qquad
P=u+\overline{\operatorname{span}}\{b_d:d\in\mathbb N\}.
$$

$J$ 是连续单射。在每个正的坐标读数上 $\rho$ 的逆映射连续，因此也是到其像的拓扑嵌入。

**定理。** 对任意非空解析集 $A\subseteq\mathcal N$，可在同一个 $H=\ell^2$ 中取原序收敛到零的级数 $a$，每项有理、有限支撑，满足

$$
\boxed{\quad \operatorname{SR}(a)\cap P=J[A].\quad} \tag{1}
$$

空集用零级数即可。即使把 $P$ 换成紧凸集 $u+\{\sum_d w_d t_db_d:0\le t_d\le1\}$，等式仍成立。特别地，某条条件收敛级数的**整个**和集是解析完全的，因而非 Borel。所有收敛性都按范数理解。

证明的核心是两次不同方向的控制。每层可供选择的编号没有有限上界。一个给定的收敛重排却必须在那一层最终稳定到有限多个整数选择。更深层可付的代价趋零，故无须对所有层预先指定同一个有限截止时刻。

## 2　一个局部二值级数

取相互独立的均匀坐标 $X_k\in\{1,\dots,M_k\}$，$M_k\ge16$ 为完全平方数，趋于无穷。项由以下整数值随机变量组成，每项各用一次。

$$
a^k_i=\mathbf1_{\{X_k=i\}},\qquad
b^k_{ij}=-\mathbf1_{\{X_k=i,X_{k+1}=j\}} .
$$

这是 Kadets 的构造，见 [Wojtaszczyk，第 2 节，尤其命题 2.1 和推论 2.7](https://arxiv.org/pdf/0803.0415#page=2)。设一个有限选择的和为 $F$，记 $m=\mathbb EF$，$G=F-m$。

- **取得零。** 每个 $a_i^k$ 后面接上所有 $b^k_{ij}$。每组的和为零，组内部分和的 $L^2$ 范数至多 $M_k^{-1/2}$。
- **取得一。** 先取完整的第零层正项。此后在每个 $a^{k+1}_j$ 后面接上所有 $b^k_{ij}$，此处固定 $j$。仍然每组和为零，组内偏差至多 $M_{k+1}^{-1/2}$。

### 取整误差按方差计

设 $F$ 是任意整数值平方可积随机变量，$m=\lfloor m\rfloor+\theta$，$0\le\theta<1$。由整数 $z$ 满足 $z(z-1)\ge0$，应用于 $z=F-\lfloor m\rfloor$ 得

$$
\operatorname{Var}(F)\ge\theta(1-\theta),\qquad
\operatorname{dist}(m,\mathbb Z)\le 2\|G\|_2^2. \tag{2}
$$

常数二在 $\theta=1/2$ 时达到。右端是范数的平方，这使无穷多个编号的误差可在同一层相加。

### 为什么极限只能是零或一

给出一种只用独立性和两个交叉时刻的证明。若沿某个排列 $F_N\to h$ 于 $L^2$，那么极限是常数。任意固定的有限坐标组在充分晚时与所有尚未读完的项分离。确切地说，先让所有 $k\le m$ 的正、负项均读完，它们的总和为零。余项只依赖 $X_{m+1},X_{m+2},\ldots$。故 $h$ 与每个有限坐标函数的中心化部分正交，由柱函数稠密得证。由 (2) 知常数 $h$ 是整数。

选 $N_0$ 使一切 $N\ge N_0$ 都有 $\|F_N-h\|_2<1/100$。在前 $N_0$ 项所用坐标右边取一个切口 $k$。在此后任一时刻写

$$F_N=L+R-B.$$

这里 $L$ 收纳层号 $\le k$ 的正项与层号 $<k$ 的负项，$R$ 收纳层号 $>k$ 的正负项，$B$ 为已读的第 $k$ 层负项之和取反。$L,R$ 是相互独立的整数值函数。$B$ 是零一函数，$\beta=\mathbb EB$ 随时间不减。记 $x=\mathbb EL$。它从距 $h$ 不足 $1/100$ 的位置出发，最终恒为一，每步变化不超过 $1/16$。

给任意整数 $j$，令 $U=L-j$，$V=R-h+j$，$D=F_N-h$。于是 $U+V=B+D$。由独立性和整数约束，

$$
\begin{aligned}
2\mathbb EU\,\mathbb EV
&\le\mathbb E[(U+V)(U+V-1)]\\
&=\mathbb E[D^2+(2B-1)D]<0.011 .
\end{aligned} \tag{3}
$$

设 $x=j+\alpha$，$3/16\le\alpha\le13/16$。保持 $j$ 不变。在展开式中，分别用 $V(V-1)\ge0$ 和 $V(V+1)\ge0$，第二种用法把交叉项的下界变成 $2(\mathbb EU-1)\mathbb EV$。合起来得到

$$2\alpha(\beta+\mathbb ED-\alpha)<0.011,\qquad
2(\alpha-1)(\beta+\mathbb ED-\alpha)<0.011.$$

由此 $|\beta-\alpha|<0.04$。若 $h\ge2$，取 $x$ 首次降到 $h-1/4$ 及首次降到 $h-3/4$ 以下或相等的时刻。前者小数部分属于 $[11/16,12/16]$，后者属于 $[3/16,4/16]$。这迫使 $\beta$ 下降。若 $h\le-1$，取首次上升到 $h+3/4$ 和 $h+5/4$ 以上或相等的时刻。小数部分依次属于 $[12/16,13/16]$ 和 $[4/16,5/16]$，仍迫使 $\beta$ 下降。两种情形都矛盾，故 $h\in\{0,1\}$。

## 3　可数多列合在一起不会制造额外的分量

把二值级数复制到每个位置 $(d,i)\in\mathbb N^2$。第三个指标 $k$ 是该副本的内部层号。取 $M_{d,i,k}=4^{d+i+k+2}$。给每个副本单独分配正交的中心化函数空间 $H_{d,i}$，它也与所有公共坐标正交。下节将指定公共向量 $v_{d,i}$，满足 $\|v_{d,i}\|\le 4w_d$。

将该副本的每一项 $f$ 换成

$$
T_{d,i}f=(\mathbb Ef)v_{d,i}
      \oplus w_d(f-\mathbb Ef)_{d,i}.\tag{4}
$$

对于每个固定副本，有限坐标函数的中心化读数最终消失。故任何范数收敛的重排在每个 $H_{d,i}$ 上的极限都是零，从而在整个私有正交和上的极限也为零。截面内的目标已经预先指定所有私有坐标为零，核验截面等式只用这一条件。

### 每一层的选择最终有限

给一个收敛重排。在时刻 $N$ 记各副本的原始函数和、均值和中心化部分为 $F_{d,i,N},m_{d,i,N},G_{d,i,N}$。任意时刻只有有限多项不为零。对每个固定 $d$ 有

$$
\sum_i\operatorname{dist}(m_{d,i,N},\mathbb Z)
 \le 2\sum_i\|G_{d,i,N}\|_2^2
 \le \frac{2}{w_d^2}\|\text{全部私有坐标的部分和}\|^2\longrightarrow 0.\tag{5}
$$

令右侧小于 $1/8$ 并从此保持。一份副本的均值每步改变不超过 $1/16$。因此**这一层所有副本的最近整数从同一时刻起都不再改变**。那一刻只有有限多项已读，故这些整数 $z_{d,i}$ 对每个 $d$ 都只有有限支撑，且

$$
\lim_{N\to\infty}\sum_i|m_{d,i,N}-z_{d,i}|=0.\tag{6}
$$

对固定 $(d,i)$，原始函数和遂在 $L^2$ 中趋于常数 $z_{d,i}$。限于这份副本的读出顺序仍然是其全部项的置换，故第 2 节给出 $z_{d,i}\in\{0,1\}$。对每个只涉及有限多层、各层系数有界的公共坐标，都可由 (6) 逐层以 $z_{d,i}$ 代替 $m_{d,i,N}$。这个推论没有对所有层交换求和与极限。

### 指定每层选一个时总能实现

若第 $d$ 层只选 $i_d$，令该副本取得一，其余副本取得零。把每个被选副本的首层正项合成一个有序的有限组，其余项依第 2 节分成净和为零的组。按任意枚举依次完整地读每组。即使首层正项组晚于若干零和组，组端点的求和与组内偏差的估计完全相同。

非零组的总和绝对收敛，因为 $\sum_d\|v_{d,i_d}\|\le4\sum_d w_d$。非零组的内部偏差至多 $5w_d$。零和组的内部偏差至多 $5w_d/\sqrt{M_{d,i,k}}$，这里 $k$ 是该组正项所在的内部层号。任意给定正精度，只会有有限多个组违反精度要求。于是整条重排收敛到 $\sum_d v_{d,i_d}$。若全选零，同样得到原序和零，以下就以此顺序为初始枚举。

### 为什么可以使用有理有限支撑坐标

私有空间只需每个单坐标的中心化函数空间和每对相邻坐标的中心化张量积的正交和。写 $p=1/M_k$，$q=1/M_{k+1}$，$E_i=\mathbf1_{\{X_k=i\}}-p$，$E'_j=\mathbf1_{\{X_{k+1}=j\}}-q$。正项的中心化部分为 $E_i$，负项的中心化部分为 $-qE_i-pE'_j-E_i E'_j$。它们都是有限维表。把单坐标表的每个值除以 $\sqrt{M_k}$，两坐标表的每个值除以 $\sqrt{M_k M_{k+1}}$，便得到标准欧氏范数下的等距表示。分母全为整数。这也直接说明每个私有标量坐标只出现在有限多个项中，最终和为零。

## 4　用相邻两层的等式读出任意解析集

取连续函数 $F:\mathcal N\to\mathcal N$，像恰为 $A$，再固定 $\mathcal N$ 的稠密列 $p_i$。对每个 $d$ 取一个函数 $\lambda_d(i)\in(0,1]\cap\mathbb Q$，使

$$
\lambda_d(i)=\lambda_d(j)
\iff
(p_i|_{d+1},F(p_i)|_{d+1})=(p_j|_{d+1},F(p_j)|_{d+1}).
$$

把有限表对单射编码成自然数，再用 $\rho$ 即可。现在令

$$
\begin{aligned}
v_{d,i}={}&w_d r_d+w_d\rho(F(p_i)(d))b_d+w_d\lambda_d(i)c_d\\
&-\mathbf1_{\{d>0\}}\,w_{d-1}\lambda_{d-1}(i)c_{d-1}.
\end{aligned}\tag{7}
$$

末项在 $d=0$ 时省略。正交性给出 $\|v_{d,i}\|\le\sqrt7\,w_d$。每个向量只有至多四个公共坐标，每个公共坐标只涉及一层或相邻两层。

若某重排和在 $P$ 中，第 $d$ 层的 $r_d$ 坐标与 (6) 给出 $\sum_i z_{d,i}=1$。二值性迫使该层只选中一个编号 $i_d$。$c_d$ 坐标为零又给出

$$\lambda_d(i_d)=\lambda_d(i_{d+1}).$$

因此所有 $p_{i_d}$ 的相应前缀首尾相接，拼成一个 $p\in\mathcal N$。同理，输出前缀也拼成一个 $y$。有 $p_{i_d}\to p$，$F(p_{i_d})\to y$，由连续性得 $y=F(p)\in A$。第 $d$ 个 $b_d$ 坐标正是 $w_d\rho(y(d))$。这证明 (1) 的一个包含方向。

反过来，若 $y=F(p)$，对每个 $d$ 由连续性与稠密性选 $p_{i_d}$，使输入和输出都在前 $d+1$ 位分别与 $p,y$ 相同。由第 3 节选择相应副本，得到实际的收敛重排。式 (7) 中全部 $c_d$ 坐标相消，得到 $J(y)$。证明完毕。

## 5　为什么整个和集就能非 Borel

取一个通用解析集 $U\subseteq\mathcal N^2$，按奇偶位把两个序列交织后视为 $\mathcal N$ 的子集 $A$。[圆弧说明第 7 节](Arc.zh.md) 及 [Lean 对角论证](../../../MathlibBridge/AnalyticCodes.lean) 给出通用性与非 Borel 性。由 (1)，$J^{-1}[\operatorname{SR}(a)]=A$。若整个和集为 Borel 集，连续逆像也为 Borel 集，矛盾。每个解析子集都可以先固定一个通用代码、再交织、最后应用 $J$，从而连续一一归约到同一个和集。

另一方面所有置换构成 Baire 空间中的 Borel 集，有限部分和依赖于有限前缀。在完备度量空间中，可把柯西速率一起记录，得到极限的连续表示。所以和集一定解析。这一[一般上界](../../../MathlibBridge/PeakRates.lean)已经形式化。结合上下界得到解析完全性。还可取 $A$ 为非空解析非 Borel 集，原序和为零，另有非零可达和，因此级数确为条件收敛。

## 6　容易误读的地方

1. **所有项都被读取。** 二值来自同一副本内两种不同的完整分组顺序。选择零或一不涉及删项。
2. **一层内部的代价必须一致。** 若直接让第 $i$ 个副本的私有权重随 $i$ 趋零，(5) 中无法统一控制远处编号。这里缩小的是每个单项的大小。同一层激活整个正组的代价仍在固定尺度上。
3. **不同层的代价必须衰减。** 每层要激活一个副本，若沿层号仍需付同一个非零代价，会破坏实现方向。两个方向的尺度选择各有其用。
4. **截面没有自由投影。** $r_d$、$c_d$ 和全部私有坐标预先指定。$J$ 是对整个和集取连续逆像。证明不以“某投影非 Borel”推断原集合非 Borel。
5. **不要求无限和是逐项内部对象。** 所有计算基于有限选择、实数范数、自然数排列和逐层稳定。有限阶段与极限之间的差别是，任一给定日程在每层都会固定一个编号，但对所有可行日程并不存在一张事先足够的有限编号表。

## 7　复核入口

定理、级数和极限的定义可以分开读。

| 核验项 | 文件和声明 |
|---|---|
| 任取自然数置换，读全部有限前缀 | [HilbertRanges](../../../MathlibBridge/HilbertRanges.lean) 的 `SumRange`、`sums`、`NullSum` |
| 私有分量按 $L^2$ 范数相加 | [HilbertRoom](../../../MathlibBridge/HilbertRoom.lean) 的 `Room`、`row_energy` |
| 二值证明的算术与时序 | [HilbertMoments](../../../MathlibBridge/HilbertMoments.lean) 的 `ZVal.round`、[HilbertCrossing](../../../MathlibBridge/HilbertCrossing.lean) 的 `Cut.track`、[HilbertBinary](../../../MathlibBridge/HilbertBinary.lean) 的 `only_bits` |
| 私有误差、有限支撑与统一读数 | [HilbertDeposit](../../../MathlibBridge/HilbertDeposit.lean) 的 `layer_bound`、[HilbertLayers](../../../MathlibBridge/HilbertLayers.lean) 的 `Settles.layers` |
| 用一层一项及相邻层等式恢复输入 | [HilbertObserve](../../../MathlibBridge/HilbertObserve.lean) 的 `Settles.decode`、[HilbertLabels](../../../MathlibBridge/HilbertLabels.lean) 的 `necessary` |
| 逐项形成真正的双射，任意组内顺序的误差消失 | [HilbertPackets](../../../MathlibBridge/HilbertPackets.lean) 的 `by_packets`、[HilbertSmallGroups](../../../MathlibBridge/HilbertSmallGroups.lean) 的 `groups_shrink`、[HilbertRealization](../../../MathlibBridge/HilbertRealization.lean) 的 `realizes` |
| 在同一个正交直和中实现截面等式，再转移到标准实 $\ell^2$ | [HilbertTransport](../../../MathlibBridge/HilbertTransport.lean) 的 `model_in_l2`、[HilbertComplete](../../../MathlibBridge/HilbertComplete.lean) 的 `slice_analytic`、`realize_l2`、`non_borel_sum_range` |

Lean 将 $M_{d,i,k}$ 写成从内部层号 $d+i$ 起使用 $4^{k+2}$，早于该起点的项置零。最终空间 `L2Nat` 按定义是 `lp (fun _ : ℕ => ℝ) 2`。`NullSum` 指原序部分和趋于零。`¬Summable a` 在 Mathlib 中排除有限子集网的无条件可和性。另有一条单独的结论排除范数可和性。

**形式化边界。** 闭截面等式在正交直和模型中形式化。向标准实 $\ell^2$ 的转移使用可分闭线性包和等距嵌入，保留连续单射逆像、解析完全性与非 Borel 性。纸面第 3 节的具体有理坐标实现与紧凸截面的附加陈述未写进该 Lean 总定理。优先权和文献问题的对应也不由 Lean 判定。

[复验程序](check_hilbert.py) 只加载 Mathlib 及其依赖和本证明的源文件。库的版本由 `MathlibBridge/lake-manifest.json` 固定。已配置该缓存后可执行

```powershell
python markdown/Clamps/Supertasks/check_hilbert.py
```

仅有另一个工作树的缓存时，加 `--packages` 指向该工作树的 `MathlibBridge/.lake/packages`。复验程序逐个检查外部依赖的提交号，不使用其他工作树的 YesMetaZFC 产物。标准命题只允许 `propext`、`Classical.choice`、`Quot.sound`。
