# 内化依赖类型长扩张子与策略迭代微内核（TeleKernel）

首个主定理针对一个旧短扩张子无法按原标签表示的坐标。令 $\lambda=\kappa^+$，取 $P=\mathcal P_\kappa(\lambda)$ 上的正规细 $\kappa$-完备超滤 $U$。在其超幂嵌入 $j=j_U$ 中，$\delta=\sup j''\lambda$ 满足 $j(\kappa)<\delta< j(\lambda)$。新内核应从包含 $\delta$ 的有限支撑族构造扁平超幂，证明它与原 $U$-超幂同构，并从 $\delta$ 的单点测度还原 $U$。

**形式化范围。** 下文的支撑、函数、测度、公式程序、树、秩和嵌入图都是背景模型 $\mathcal M$ 内的集合。$X,Y$ 表示其中的源和目标，谈论序数种子时取传递隶属结构。$\omega$ 始终是 $\mathcal M$ 的内部 $\omega$，良基性也在所指明的模型中解释。文中写作 $j_U$ 的全宇宙超幂，在 Lean 中落实到包含所用数据的集合源及其实际代表池。命名空间拟为 `YesMetaZFC.SetTheory.TeleKernel`，`tk_*` 是待实现接口。文中链接的仓库声明是复用入口。[证明命名规范](ProofNaming.md) · [工程约定](AGENTS.md)

## 1. 从断层单点恢复正规细测度

### 1.1 后继基数上的满分割与源内解码

首个实例在 ZFC 中固定不可数正则基数 $\kappa$ 及 $\lambda=\mathop{\mathrm{Hartogs}}\nolimits(\kappa)=\kappa^+$。设 $U$ 是 $P=\mathcal P_\kappa(\lambda)$ 上的正规细 $\kappa$-完备超滤。令 $j=j_U$，$p(x)=\sup x$。细性给出 $j''\lambda\subseteq[\mathrm{id}_P]_U$，正规性把种子的每个成员代表压为常值，故 $[\mathrm{id}_P]_U=j''\lambda$。于是 $[p]_U=\delta=\sup j''\lambda$。$\lambda$ 的正则性给出 $p(x)<\lambda$，结合 $\kappa+1<\lambda$ 得 $j(\kappa)<\delta< j(\lambda)$。

**先在 $S=S^\lambda_\omega=\{\nu<\lambda:\mathop{\mathrm{cf}}\nolimits(\nu)=\omega\}$ 上构造满分割。** 在源中取理想 $J_S=\{A\subseteq\lambda:A\cap S\in\mathrm{NS}_\lambda\}$。$S$ 平稳，故 $J_S$ 是真正规有界理想。现有 `co_ulam_rows_l` 对名为 `ω` 的底集形参只要求它属于 `Ω` 且 `Ω` 是它的 Hartogs 数，可直接实例化为 `(ω := κ) (Ω := λ)`。在 $J_S$ 上调用行引理，用正行指标集的递增枚举重编号到 $\lambda$，再把每块与 $S$ 相交，得到两两不交的平稳集 $(T_\xi)_{\xi<\lambda}$，各块都包含于 $S$。正行指标集无界且 $\lambda$ 正则，故该枚举确有 $\lambda$ 项。[Ulam 矩阵的行引理与重编号](../YesMetaZFC/SetTheory/Pmax/Condition/UlamMatrix.lean)

取 $R=S\setminus\bigcup_{\xi<\lambda}T_\xi$，置 $S_0=T_0\cup R$，对 $0<\xi<\lambda$ 置 $S_\xi=T_\xi$。这样每块仍平稳，各块不交，且 $\bigcup_{\xi<\lambda}S_\xi=S$。反向识别时，每个源中可数共尾点都有唯一的分块指标。

**由平稳反射解码。** 对 $\eta<\lambda$ 且 $\omega<\mathop{\mathrm{cf}}\nolimits(\eta)<\kappa$，令

$$
z_\eta=\{\xi<\eta:S_\xi\cap\eta\text{ 在 }\eta\text{ 中平稳}\},\qquad
B=\{z_\eta:\eta<\lambda,\ \omega<\mathop{\mathrm{cf}}\nolimits(\eta)<\kappa,\ \sup z_\eta=\eta\}.
$$

反射的每一块都命中 $\eta$ 中同一条序型为 $\mathop{\mathrm{cf}}\nolimits(\eta)$ 的闭无界集，故 $\lvert z_\eta\rvert<\kappa$。由 $\sup z_\eta=\eta$，$p\restriction B$ 单射。

要证 $B\in U$，在目标计算 $z^{\,j(\vec S)}_\delta=j''\lambda$。种子 $s=j''\lambda\in j(P)$ 有序型 $\lambda$，故 $\mathop{\mathrm{cf}}\nolimits^Y(\delta)=\lambda< j(\kappa)$。对目标中 $\delta$ 的任一闭无界集 $C$，在 $\nu\mapsto\sup j''\nu$ 下拉回其聚点，得到 $\lambda$ 上的闭无界集。每个 $S_\xi$ 都命中它，且 $j$ 在这些可数共尾点连续，故 $j(S_\xi)$ 在 $\delta$ 反射。反向，反射的像分割块命中 $s$ 的聚点集于一个可数共尾点 $j(\nu)$。由满覆盖取唯一的 $\xi$ 使 $\nu\in S_\xi$，再由像分割的不交性知该块的指标是 $j(\xi)$。因此 $s\in j(B)$。[Solovay 上确界引理，定理 1.8](https://paulblarson.github.io/tor_Woo_L_cor.pdf#page=2)

在 $p[B]$ 上取 $p\restriction B$ 的唯一逆图，在其余位置取 $\varnothing$，得到源内集合函数 $b:\lambda\to P$。给定分割后，每个函数值由唯一性确定。不同可用分割给出的逆图在 $p_*U$ 下几乎处处相等。

### 1.2 两个商上的显式逆映射

令 $W=p_*U$，即 $A\in W\iff p^{-1}[A]\in U$。由 $b\circ p=\mathrm{id}$ 在 $B$ 上成立，得到 $b_*W=U$ 和 $j(b)(\delta)=j''\lambda$。规定两张商映射

$$
[h]_W\longmapsto[h\circ p]_U,\qquad
[f]_U\longmapsto[f\circ b]_W .
$$

第一个复合用 $b(p(x))=x$ 在 $U$ 下几乎处处成立，另一个复合用 $p(b(\eta))=\eta$ 在 $W$ 下几乎处处成立。两图保持等号、隶属和常值，因此给出结构码同构及全部内部公式码的真值保持。[内部同构保持定理](../YesMetaZFC/Model/SetTheory/Internal/Isomorphism.lean)

**`tk_sup_iso_l` 的交付结论。** 取 $\lambda=\kappa^+$、标签初段 $L=\delta+1$。第 2 节的派生族在单元组与其值的典范识别下满足 $E_{\{\delta\}}=W$。第 3 节的求值因子 $k$ 忠实反映原子关系，每个原超幂元素 $[f]_U$ 又被单点项 $f\circ b$ 命中。于是

$$
k:\mathop{\mathrm{Ult}}\nolimits_{\mathrm{flat}}(X,E)\ \cong\ \mathop{\mathrm{Ult}}\nolimits(X,U),
\qquad k\circ j_E=j_U,\qquad k(\mathbf e_\delta)=\delta .
$$

两个目标取传递坍塌后，$\mathop{\mathrm{crit}}\nolimits(j_E)=\kappa$ 且 $j_E(\kappa)<\delta< j_E(\lambda)$。满性使用原目标由 $U$ 生成这一事实。对任意背景嵌入，求值因子的像由实际支撑种子和源内函数生成。超紧实例的测度互译只对上述派生系统及所构造的解码图作断言。

### 1.3 相对源中 Solovay 解码的适用边界

记 $P^X=(\mathcal P_\kappa(\lambda))^X$，$B^X$ 为用源内满分割构造的 Solovay 集。以下两种情形分别给出 $B^X\in U$ 的证明。

1. **源内超滤。** $X\models\mathrm{ZFC}$，$U\in X$，且 $X$ 判定 $U$ 是 $P^X$ 上的正规细 $\kappa$-完备超滤。用 $X$ 内由 $U$ 定义的 $j_U^X$ 进行第 1.1 节的拉回和分离，得到 $X\models B^X\in U$。第 1.2 节的互逆图在同一源中构造。
2. **覆盖背景幂集的源。** 在背景 $\mathcal M$ 中，$\lambda=(\kappa^+)^X$ 是不可数正则基数，$\mathcal P^{\mathcal M}(\lambda)\subseteq X$。取传递的 $X,Y$ 及临界点为 $\kappa$ 的初等嵌入 $j:X\to Y$，其中 $X$ 有上述满分割、$P^X$ 和 $B^X$，$Y$ 能计算有关序型与共尾性，且 $s=j''\lambda\in j(P^X)$。令 $U=\{A\in\mathcal P^X(P^X):s\in j(A)\}$。由 $s$ 的序型及背景正则性，$\mathop{\mathrm{cf}}\nolimits^Y(\delta)=\lambda< j(\kappa)$。目标闭无界集的拉回属于 $\mathcal P^{\mathcal M}(\lambda)$，故在 $X$ 中命中每个源平稳块。反向识别所需的背景可数共尾子集也由同一覆盖进入 $X$。因此 $s\in j(B^X)$。例如 $X=V_\Theta^{\mathcal M}$，取 $\Theta>\lambda+1$ 且足以容纳这些源内数据与运算。

在第二种情形，`tk_sup_iso_l` 的单点比较恢复 $U$ 的源相对超幂，其在 $Y$ 中的像是 $H_s=\{j(f)(s):f\in X,\ \mathop{\mathrm{dom}}\nolimits(f)=P^X\}$。要识别外给 $j$ 的全部所选支撑，还须证明各有限种子属于 $H_s$，并在源内复合其代表。满到整个 $Y$ 的结论相应要求 $Y=H_s$。首个主定理取 $j=j_U$，这些代表直接来自原超幂。

**可数共尾的壳链反例。** 在 ZFC 中假设 $\kappa$ 是 $\Lambda=(\kappa^+)^V$-超紧的，取 $j_V:V\to M$，其中 $j_V(\kappa)>\Lambda$ 且 $M^\Lambda\subseteq M$。取足够高的极限秩段 $V_\theta$，在其中取大小为 $\kappa$ 的递增初等子模型链 $(N^{(n)})_{n<\omega}$，使 $\kappa+1\subseteq N^{(0)}$、$\Lambda\in N^{(0)}$，并在每次扩壳时放入一个超过 $\sup(N^{(n)}\cap\Lambda)$ 的 $\Lambda$ 中序数。令 $N_0=\bigcup_n N^{(n)}$，$\pi:X\cong N_0$ 为逆坍塌。$N_0\cap\Lambda$ 是初段，因为每个非零 $\alpha\in N_0\cap\Lambda$ 都在 $N_0$ 中有一张从 $\kappa$ 到 $\alpha$ 的满射。于是 $\lambda=(\kappa^+)^X=N_0\cap\Lambda$，$\pi\restriction\lambda=\mathrm{id}$、$\pi(\lambda)=\Lambda$，而严格递增的迹上界给出 $\mathop{\mathrm{cf}}\nolimits^V(\lambda)=\omega$。

取 $Y=j_V(V_\theta)=V_{j_V(\theta)}^M$，则 $j=j_V\circ\pi:X\to Y$ 初等且临界点为 $\kappa$。由 $M$ 的序列封闭性及秩界，$s=j''\lambda\subseteq j(\lambda)$ 在 $Y$ 中，序型为 $\lambda< j(\kappa)$，故 $s\in j(P^X)$。上述派生 $U$ 具有源相对的正规性、细性和 $\kappa$-完备性。但沿 $\lambda$ 的背景 $\omega$-共尾列取得的像列也在 $Y$ 中，因而 $\mathop{\mathrm{cf}}\nolimits^Y(\sup s)=\omega$。若 $s\in j(B^X)$，定义将强制 $\omega<\mathop{\mathrm{cf}}\nolimits^Y(\sup s)$。故 **$B^X\notin U$**。这给出了单凭源相对测度条款无法推出该解码判据的实例。

## 2. 有限支撑和源内依赖载体

### 2.1 外部标签的典范编号

设 $j:X\to Y$ 在 $\mathcal M$ 中有实际图，临界点为 $\kappa>\omega$，$\lambda\in X$ 是用作尺度上界的极限序数，且 $\delta=\sup j''\lambda< j(\lambda)$。对 $\alpha\le\delta$ 定义

$$
\mu_\alpha=\min\{\xi\le\lambda:\alpha<j(\xi)\}.
$$

集合有上界候选 $\lambda$。$\mu_\kappa=\kappa$ 来自 $j$ 对 $\kappa$ 以下的固定性，$\mu_\delta=\lambda$ 来自 $\lambda$ 为极限且 $\delta$ 是这些像的上确界。全族由背景模型内的唯一值收集取得。这个最小尺度也是可以从测度读出的量，见第 3 节。[一般滤子系统的最小尺度，引理 2.26](https://arxiv.org/pdf/1511.05326#page=15)

支撑为 $d\in[L]^{<\omega}$，其递增枚举为 $e_d:n_d\simeq d$。对 $b\subseteq d$ 令

$$
D_d=\prod_{i<n_d}\mu_{e_d(i)},\qquad
q_{db}=e_d^{-1}\circ e_b,\qquad p_{db}(u)=u\circ q_{db}.
$$

$e_d$ 在背景模型中形成，$D_d$ 由源内的有限尺度列形成。$q_{db}:n_b\to n_d$ 是唯一递增取位图，在源中并由 $j$ 固定。$p_{db}:D_d\to D_b$ 由源内函数运算得到。因而 $p_{dd}=\mathrm{id}$ 且 $p_{ca}=p_{ba}\circ p_{cb}$（$a\subseteq b\subseteq c$）。源外标签 $\alpha$ 也能参加单点和并支撑的运算，派生公式只对源内对象施加 $j$。

有限尺度列在 $X$ 中、有限种子列 $e_d$ 在 $Y$ 中，这两步可用 `sc_finite_function_l`。它只用传递性、配对、并集及包含内部 $\omega$。还要在实际源中构造有限乘积和投影图。极限秩源 $V_\Theta$ 在尺度有共同秩界时给出该实例。整个支撑族及其带标签的表属于 $\mathcal M$。[非标准有限函数的源内闭包](../YesMetaZFC/Model/SetTheory/Source/FinitePartial.lean)

### 2.2 依赖条件怎样随投影保持

`tk_ctx_d` 记录内部支撑族、非空局部载体 $C_d$ 和上述可复合的投影，空支撑载体取 $\{\varnothing\}$。分块积取 $C_d=D_d$。更一般地，对各子支撑 $a$ 给出源内局部约束 $R_a\subseteq D_a$，并形成

$$
C_d=\{u\in D_d:\ \forall a\subseteq d,\ p_{da}(u)\in R_a\}.
$$

固定 $d$ 后，用位置子集及其约束的内部有限表在源中分离 $C_d$。投影复合立即给出 $p_{db}[C_d]\subseteq C_b$。在由嵌入派生的实例中，逐个验证种子满足像约束，便有 $e_d\in j(C_d)$ 并由初等性得到非空性。这个检查有数学内容。例如，高键在低键出现时只许取 $1$、低键缺席时只许取 $0$，就会使相应二点载体为空。

此处的递增枚举适用于序数标签或带指定良序的标签。集合塔可复用“载体、投影、并支撑”这一层，具体支撑族、交迹投影、细性和集合值种子由塔自身构造。仓库已有全塔的实际投影以及种子成员恰为 $J''a$ 的定理。[塔支撑投影](../YesMetaZFC/SetTheory/Stationary/SupportProjection.lean) · [塔种子及其成员](../YesMetaZFC/SetTheory/Stationary/FullTowerSeed.lean)

## 3. 相对超滤、扁平超幂和临界点

### 3.1 相干性与正规性

在传递源上写 $\mathcal A_d=\{A\in X:A\subseteq C_d\}$。`tk_pre_d` 要求 $E_d$ 是 $\mathcal A_d$ 上的真超滤，并对源中编码的长度 $\gamma<\kappa$ 的测度一集合列封闭于交。超滤的子集二择与短交封闭是两个条款。仓库的 `Em_source_d` 已区分源内子集，`Ed_complete_d` 在背景模型中描述短交。用于一般源时，把其中的函数列量词相对化到源。`tk_coherent_d` 要求对每个 $A\in\mathcal A_b$ 有

$$
p_{db}^{-1}[A]\in E_d\iff A\in E_b .
$$

当 $j$ 如第 2 节且 $e_d\in j(C_d)$ 时，由

$$
E_d=\{A\in\mathcal A_d:e_d\in j(A)\},\qquad j(p_{db})(e_d)=e_b
$$

得到实际测度图及相干性。初等性给出子集二择，$j$ 固定短交的指标给出相对 $\kappa$-完备性。对单点 $\{\alpha\}$，在序数乘积实例中，坐标值小于 $\xi$ 的集合被测度接受恰好当 $\alpha< j(\xi)$，故最小被接受界正是 $\mu_\alpha$。[源相对测度](../YesMetaZFC/SetTheory/LargeCardinal/Extender/TreeBranch.lean) · [短交封闭](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean)

对序数初段 $L$，`tk_atoms_d` 用二点支撑读出等号和序数隶属。`tk_normal_d` 要求坐标的每个成员代表都可由更低的标签表示。写 $u_\alpha$ 为按 $e_d$ 读取的坐标。若 $\alpha\in d$、$f$ 是源内代表且 $\{u:f(u)\in u_\alpha\}\in E_d$，则有 $\beta\in\alpha$，使得在 $c=d\cup\{\beta\}$ 上 $\{v:f(p_{cd}v)=v_\beta\}\in E_c$。派生情形直接取 $\beta=j(f)(e_d)$。在良基外延的商中，原子判据给出较低种子都是前驱，正规性穷尽其余前驱，按 $\alpha$ 内部归纳即得种子坍塌为 $\alpha$。集合值种子须对全部成员代表证明相应的穷尽性。[旧层的种子前驱定理](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SeedCollapse.lean)

### 3.2 在并支撑上一次取商

`tk_pool_d` 在 $\mathcal M$ 中收集项 $(d,f)$。传递源上的 $f$ 是源内、定义域为 $C_d$ 的函数。一般结构码 $c=(X,R)$ 上，函数对象及求值均按 $R$ 解释，用 `Rf_fun_d`、`Rf_val_d` 读出实际图，并把局部载体同其源内对象的成员对应起来。只有在此对应建立后，才可把下面的 $f(u)$ 写成普通函数值。这样给模型元素重新贴标签仍保持同一求值语义。[关系码函数与求值](../YesMetaZFC/Model/SetTheory/Relations/CollectCode.lean)

令 $a=d\cup b$，$\diamond$ 分别为等号和结构关系 $R$。定义

$$
(d,f)\mathrel{\diamond_E}(b,g)
\iff
\{u\in C_a:f(p_{ad}u)\mathrel{\diamond}g(p_{ab}u)\}\in E_a .
$$

先证明真值集属于所用的源内子集代数。传递性在三个支撑的并上取滤子交，关系同余在所有涉项的共同并上作同一运算，再由相干性降回。`qt_map_exists_l` 构造规范等价类商，空支撑上的常值项给出 $j_E$。在派生实例中，

$$
k([d,f])=j(f)(e_d)
$$

由同一判据保持并反映等号和隶属，且 $k\circ j_E=j$。它已给出向传递目标的关系嵌入，故派生商的内部良基性可直接从目标拉回。第 1 节再由 $f\circ b$ 的实际代表证明满性。[规范商与下降映射](../YesMetaZFC/Model/SetTheory/Internal/Quotient.lean)

**全内部公式码的 Łoś 定理。** `tk_los_l` 先用 `sbound_exists_l` 取得内部有限变量界 $m$，合并所用 $m$ 个代表的支撑。商赋值只需在这段内部有限域上同时取得代表。原子步使用上式，`NOR` 步使用源内真值集的补与交。存在量词步要在源中实际分离逐点真值集，并统一化为同一载体上的见证函数。反向若商见证来自额外支撑，就先取并完成逐点判断，再把存在真值集沿相干律降回。上述操作在内部程序行上归纳，所需分离与统一化按实际源实例供给。第 1 节同构搬运的公式真值覆盖该例，一般源上的 `tk_los_l` 还有这项独立证明义务。[公式支撑](../YesMetaZFC/Model/SetTheory/Internal/Support.lean) · [约化幂的量词步](../YesMetaZFC/Model/SetTheory/ReducedPower/Los.lean) · [有统一化的实际壳](../YesMetaZFC/Model/SetTheory/Internal/UniformizationHull.lean)

### 3.3 临界点的充要判据

对传递源及其已良基坍塌的初等超幂，设 $\kappa$ 是源内不可数基数，各 $E_d$ 源内 $\kappa$-完备。`tk_crit_d` 取下式右端为内在判断，`tk_crit_l` 证明

$$
\mathop{\mathrm{crit}}\nolimits(j_E)=\kappa\quad\Longleftrightarrow\quad
\exists d\ \exists f\in X\
\bigl(f:C_d\to\kappa\ \land\
\forall\gamma<\kappa,\ f^{-1}[\gamma]\notin E_d\bigr).
$$

对 $\gamma<\kappa$，每个取值于 $\gamma$ 的代表必有一个测度一的常值纤维，否则所有纤维的补集构成源内短列，交为空。按 $\gamma$ 归纳即知 $j_E$ 固定 $\kappa$ 以下的所有序数。右端的 $[d,f]$ 位于 $j_E(\kappa)$ 中且超过每个 $\gamma<\kappa$。反之，若 $\kappa$ 被移动，取 $\kappa\in j_E(\kappa)$ 的代表，在例外集上改为 $0$ 即得右端函数。第 2 节派生族的见证是 $\{\kappa\}$ 上的坐标投影，因 $\mu_\kappa=\kappa$ 而确实取值于 $\kappa$。

这个取值域条件排除了一个直接反例。若每个坐标的容许值均为 $L=\kappa^+$，每个测度都集中在按标签取原值的有限赋值上，那么高标签也会避开 $\kappa$ 的每个有界初段，但整个超幂按该赋值求值就同构回原源。短实例固定载体尺度 $\kappa$ 后，坐标种子坍塌与取值域给出原来的 $L\le j_E(\kappa)$。[旧临界点计算](../YesMetaZFC/SetTheory/LargeCardinal/Extender/CriticalPoint.lean) · [短支撑长度界](../YesMetaZFC/SetTheory/LargeCardinal/Extender/UltraSupport.lean)

## 4. 可数共同纤维的秩树证明

`tk_countable_d` 在背景模型中量化递增支撑列 $(d_n)_{n\in\omega}$ 和 $H_n\in E_{d_n}$，要求存在相容的赋值列 $u_n\in H_n$，即 $p_{d_{n+1}d_n}(u_{n+1})=u_n$。在位置表示中，这等价于把 $u_n$ 按 $e_{d_n}$ 还原为标签赋值后拼成 $\bigcup_n d_n$ 上的一张图。任意列的有限个早期支撑可先取累积并，并将每个约束拉回该级。

**秩源实例。** 取 $X=V_\Theta^{\mathcal M}$，$\Theta$ 为极限，全部局部序数尺度 $\le\lambda$，其中 $\lambda$ 为无限良序基数且 $\lambda^+<\Theta$。在这个实例中可在背景 ZF 内推出 `tk_countable_d`。

1. 令 $T$ 的长 $m$ 节点为 $(u_i)_{i< m}$，其中 $u_i\in H_i$ 且相邻两级相容。位置编码后的约束列和有限取位图列有共同的低秩界，连同 $T$ 都属于 $X$。原标签列可在 $X$ 之外。
2. 长 $m>0$ 的历史由 $(m,u_{m-1})$ 唯一决定。由投影复合，$u_i=p_{d_{m-1}d_i}(u_{m-1})$ 对每个 $i< m$ 成立。候选末项合法当且仅当这些投影分别属于 $H_i$。把空根送到空列，把非空节点送到 $\langle m\rangle^\frown u_{m-1}$。这给出 $T\hookrightarrow\lambda^{<\omega}$，也区分了空根与末支撑为空的非空历史。
3. `oc_seq_tables_l` 为这些有限序数列给出典范序数码及逆表，沿码的序数次序拉回即得节点良序。`ZF.fseq_bound_l` 另给 $\lambda^{<\omega}\hookrightarrow\lambda$，故 $\lvert T\rvert\le\lambda$。两者都覆盖内部非标准有限长度。编码在背景中完成，`rt_oc_seq_l` 的源内绝对性接口适用于自然数值列。[序数列编码表](../YesMetaZFC/SetTheory/Ord/Code/Sequence.lean) · [ZF 中的有限列基数界](../YesMetaZFC/SetTheory/Card/FiniteSequenceCountable.lean) · [秩源中的折叠码](../YesMetaZFC/Model/SetTheory/Internal/OrdinalFoldSource.lean)
4. 若 $T$ 无枝，则延长关系良基。在处处可再延长的非空节点子集中，每步取码最小的延长便会生成一条枝。由 ZF 的良基递归取得规范满秩，按码取每个秩值的最小代表，可知值域序数小于 $\lambda^+$。结合 $T$ 的低秩界，秩图 $r$ 属于 $X$。
5. 对每个内部 $n$，种子历史 $(e_{d_i})_{i\le n}$ 属于 $j(T)$，因为 $H_i\in E_{d_i}$ 且像投影取到前一级种子。$\mathcal M$ 中的整列种子历史构成像树的一条枝。沿它读取 $j(r)$ 就在 $\mathcal M$ 中得到下降序数列，矛盾。原树于是有枝，给出共同纤维。应用初等性的对象是 $r\in X$，整条像枝只需在 $\mathcal M$ 中形成。

$\lambda^+<\Theta$ 是上述实例保证秩图可用的充分界。对别的源，证明需实际找到并传输该树的秩，或另证共同纤维。现有 `tree_rank_onto_l` 用内部 DC 从一般无枝树取得满秩，可复用其良基递归部分，并以第 4 步按序数码取最小延长替换选枝。对抽象扩张子，从商非良基性抽出下降链、再提升为整列代表，另需相应的源内选列证明。旧 `ep_limit_wf_l` 在这里使用 DC。传递坍塌另证关系外延性，构造实际坍塌图后才搬运初等性。`tk_ext_d` 在相对预扩张子的基础上汇集对应实例的临界点、种子前驱及共同纤维性质。[内部树秩](../YesMetaZFC/SetTheory/Descriptive/Tree/TreeWellFounded.lean) · [旧商良基性](../YesMetaZFC/SetTheory/LargeCardinal/Extender/WellFounded.lean) · [坍塌图的内部初等性](../YesMetaZFC/Model/SetTheory/Internal/Collapse.lean)

## 5. 跨源复制与策略迭代

**跨源施加。** $Q$ 为扩张子所属模型，$N$ 为施加源。`tk_agree_d` 在每个局部载体 $C_d$ 上比较两侧读出的子集。在共同传递表示中，$\mathcal P^N(C_d)=\mathcal P^Q(C_d)$ 是可用的充分条件。只用到单向搬运的结论取对应的子集包含。对固定短尺度，通过源内有限乘积编码回收旧的一致性条件。对混合尺度和一般依赖约束，需要验证真实 $C_d$ 上的子集和投影图。原关系码中的这一步使用成员对应来识别两侧对象。[施加源的相对条件](../YesMetaZFC/SetTheory/LargeCardinal/Extender/TreeBranch.lean) · [关系码上的复制图](../YesMetaZFC/SetTheory/LargeCardinal/Extender/RawCopyMaps.lean)

**复制嵌入的逐点一致性。** 给定实际复制图 $\pi:N\to\bar N$ 和 $\sigma:Q\to\bar Q$，标签的像从所属模型的支撑表读取。`tk_copy_square_l` 除 `tk_agree_d` 外，显式要求在共同表示下，对每个 $d$ 均有

$$
\pi(C_d)=\sigma(C_d)=\bar C_{\sigma(d)},\qquad
\forall A\in\mathcal A_d,\quad \pi(A)=\sigma(A),
\qquad \mathcal A_d=\mathcal P^N(C_d)=\mathcal P^Q(C_d).
$$

对关系码，上式指局部载体与子集对象分别由两条图映到对应的目标对象，并与投影交换。设 $A$ 是并支撑 $d$ 上的一个源真值集。由 $\pi$ 的初等性及真值集的源内定义，复制参数的目标真值集是 $\pi(A)$。由所属侧的初等性及 $\bar E=\sigma(E)$，有

$$
A\in E_d\iff\sigma(A)\in\bar E_{\sigma(d)}
          \iff\pi(A)\in\bar E_{\sigma(d)}.
$$

最后一步使用逐点一致性。另在目标侧证明 $\bar E$ 能决定 $\bar N$ 所用的真值集，包括新支撑上的真值集。此时项映射 $(d,f)\mapsto(\sigma(d),\pi(f))$ 下降为初等复制，给出常值方块 $\pi'\circ j_E^N=j_{\bar E}^{\bar N}\circ\pi$ 和坐标种子的像。[短尺度的映射一致性](../YesMetaZFC/SetTheory/LargeCardinal/Extender/TreeBranch.lean) · [对应编码的交换条件](../YesMetaZFC/SetTheory/LargeCardinal/Extender/RawCopyMaps.lean)

两步复制要覆盖每个用到的局部载体及其子集对象。若把这些对象及其投影编码在 $H(\mu_d^+)$ 中，其中 $\mu_d$ 是已证明的局部遗传大小界，则覆盖各层的统一高度按 $\sup_d\mu_d^+$ 估算。长尺度可以超过 $\kappa^+$。定理自身只读取上述对象上的逐点等式，下一步的共同秩段、有界代表覆盖和强度保持仍要在同一方块上证明。[有界代表复制](../YesMetaZFC/SetTheory/LargeCardinal/Extender/CopyBounded.lean)

**后继与极限。** `tk_hist_d` 编码树序 $T$、节点模型 $M$、区间映射 $G$、动作历史 $A$，并由 $A$ 分离出截断入边的终点集 $D_{\mathrm{drop}}$。全定义域初等图 $i_{\eta\zeta}:M_\eta\to M_\zeta$ 的索引精确取为

$$
\eta\le_T\zeta,\qquad (\eta,\zeta]_T\cap D_{\mathrm{drop}}=\varnothing.
$$

标记属于进入节点的那条边，故左端开、右端闭。这样每个节点都有恒等图，在截断终点也能重新起算满定义域映射。无 drop 后继验证所属源和施加源的可施加性，构造规范商并在这些区间上复合。若 $\nu=\beta+1$ 的入边截断，动作只记录前驱 $M_k$ 的实际截断段 $P$ 及这一步的 $j_E:P\to M_\nu$，并将 $\nu$ 加入 $D_{\mathrm{drop}}$。各步初等程度由相应截断定理给出。

在极限 $\tau$，若所选共尾枝有一段共尾的无 drop 尾枝，则只沿该尾枝取直接极限。若有最后一次 drop，可从其终点开始。若 drop 有界而无最大元，可从界以上的任一枝节点开始，经共尾限制识别同一极限；运行需要唯一状态码时，用最小可用尾枝起点作规范选择。drop 在枝上共尾的情形另需精细结构的极限存在与良基定理。长扩张子沿枝平移和丰满树还需在新的工作节点恢复局部可施加性。[分支直接极限](../YesMetaZFC/Model/SetTheory/DirectedSystem/README.md) · [极限树图](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/LimitDiagram.lean)

**策略与遗传包络。** 对正则 $\chi$，先证明初始模型、实际动作和返回数据属于 $H(\chi)$，再用历史长度小于 $\chi$ 及正则性，控制节点图、边图和动作列的传递闭包。一般关系码的载体基数只能控制元素个数，还需控制这些元素的传递闭包。`tk_run_exists_l` 使用在每个可达历史上给出唯一合法动作的内部策略函数图，按内部序数递归得到唯一运行。多值应答关系要从实际应答中构造选择图。旧 nice 树的可迭代性、弱迭代应答和反射壳返回，分别要给出相应策略及返回嵌入。[遗传包络与运行](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/Weak.lean) · [返回因子](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/ReturnFactor.lean)

## 6. 新内核能解决哪些痛点

按本次工作区两个目录中的 `.lean` 文件计数，`Extender` 有 91 个，`Iteration` 有 84 个。直接出现 `Cp0_d` 的有 33 个，直接出现 `Ep_component_d` 或 `Ep_system_d` 的有 43 个，两组交叠 13 个，共涉及 **63 个不同文件**。这个口径含定义和引用，适合定位首批迁移点。每个文件中可省去的证明量还取决于它承担的数学结论。[Extender 模块索引](../YesMetaZFC/SetTheory/LargeCardinal/Extender/README.md) · [Iteration 模块索引](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/README.md)

| 痛点 | 预计收益 | 决定收益的具体结果和边界 |
| --- | --- | --- |
| 单尺度限制支撑长度 | 高，增加跨越 $j_E(\kappa)$ 的实例 | 首个同构在 $\lambda=\kappa^+$ 的源内正规细测度上给出 $b_*E_{\{\delta\}}=U$。覆盖背景幂集的秩源可恢复相对种子超幂。其他外部源受第 1.3 节反例约束。 |
| 有限支撑合并与反复给坐标图 | 高，序数支撑的调用方只给 $b\subseteq d$ | 递增枚举唯一决定 $q_{db}$，并支撑唯一决定公共比较处。非标准有限闭包、投影复合，以及从旧元组消除重复坐标的证明可集中处理。 |
| 每个支撑先造商，再拼装支撑极限 | 高，可计算构造次数 | 若同一次超幂有 $m$ 个支撑分量，旧表示需 $m$ 个分量商和一次支撑直接极限。新表示只构造一次等价类商。源内分离、真值集、内部 Łoś 及所需坍塌仍各有证明。 |
| 可数共同纤维中的重排和封闭假设 | 对有界序数秩源高，一般源视实例而定 | 末项和长度确定整段历史。一层内部有限序列码给出节点良序，现成 ZF 基数界给出 $T\hookrightarrow\lambda$。秩图的源内归属和抽象商的代表选列仍需分别保证。 |
| 隶属模型、原关系码和有界池重复做商 | 中，可共享商、常值和坐标方程 | 复制还需两张嵌入在每个局部子集对象上逐点一致。原关系码负责读出该对应，源内统一化与有界代表覆盖仍各有用途。 |
| 后继、极限、策略运行反复装配 | 中，无 drop 区间可共享局部步骤 | 截断处只存一张单步图，无 drop 尾枝复用现有分支极限。策略总性、良基选枝、$H(\chi)$ 遗传界和壳返回仍决定可迭代性证明的工作量。 |
| 一般平稳塔、长扩张子平移、精细结构 drop | 对公共接口有帮助，主定理收益待证 | 塔需要实际交迹、细性、正规性与泛型见证。平移需要目标节点的一致性，drop 需要截断及其初等程度。首个超紧同构只解决其中的特定测度实例。 |

工程上最有把握估计的是**一次超幂的造商次数**和**序数支撑调用方需要给出的坐标图数**。源码净减量与编译时间要在同一条短扩张子调用路径迁移后实测。Solovay 解码、一般源的全码 Łoś 和跨源复制各有新的证明成本，旧稿的总行数预算据此撤回。

## 7. 证明顺序与整层迁移

1. **先攻断层同构。** 首航固定 $\lambda=\kappa^+$。在源内将 `co_ulam_rows_l` 实例化到 $(\kappa,\lambda,J_S)$，补齐 $S^\lambda_\omega$ 的分割后构造 $B$ 和唯一逆图。以实际源内正规细测度构造 $W$ 及两张商逆映射，再接入 `TeleKernel/Context`、`Derive`、`Quotient` 的派生族与扁平求值，交付 `tk_sup_iso_l`、常值交换及 $\delta$ 的种子像。外给嵌入及种子的相对应用走第 1.3 节的幂集覆盖定理，其比较目标是对应的种子超幂。
2. **迁移短扩张子和秩源施加。** 在固定尺度 $\kappa$ 上对齐旧元组与新支撑的重复坐标、重排、测度和代表求值。交付一般内部 Łoś、临界点、种子坍塌及按末项编码的秩源共同纤维。跨源施加后，在原关系码的真实调用中证明两张嵌入对局部子集逐点一致，再迁移复制和强度保持。[旧共同纤维](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/JointFiber.lean) · [源内共同纤维](../YesMetaZFC/SetTheory/LargeCardinal/Extender/SourceJointFiber.lean)
3. **迁移迭代和下游。** 先交付无 drop 区间的后继、共尾尾枝的极限、策略运行和实际返回定理，再迁移 `Types`、`Game`、`Demand`、`Absorption`、`Determinacy` 与 `Pmax` 中相应入口。每层调用方全部转入后移除该旧层。平稳塔互译、长扩张子平移、丰满树和 $J_\alpha[A]$ 截断按各自原生定理推进。下游交付以 `wd_lr_ad_l` 等原定理的假设和结论为准。[迭代树入口](../YesMetaZFC/SetTheory/LargeCardinal/Iteration/README.md) · [决定性主定理](../YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean)

将这些构造写成 Lean 时，`*_d` 公开集合上的判断，`set_predicate` 编译需要进入分离、收集或反射的公式。图和逆图均以模型内集合及其存在唯一性实现。模块和编译时限沿用仓库约定，构建使用 `lake build`。[证明工程指南](ENGINEERING.md)
