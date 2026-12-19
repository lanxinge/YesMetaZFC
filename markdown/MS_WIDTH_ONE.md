# 宽度一的相容化与按成功输入缩短序型

本篇从 [Schimmerling–Zeman 2004，以下简称 SZ](https://doi.org/10.1142/S0219061304000310) 的 Theorem 3.1 取出原稿引理 9.3 所需的方阵部分。这里只要求在 $W$ 内得到集合序列，不证明该定理另述的在每个坍缩段上的统一可定义性。编号按作者的 89 页稿，第 3 节从第 59 页开始。§§1–3 保留其两类结构，展开本题使用的局部凝聚和参数选取。§4 改用偏函数的定义域，代替每个输入所生成的整个可数壳。§5 只消费相容和短序型。所需 club 见[索引转换](MS_INDEX_TRANSLATION.md)。[普通迭代](MS_ORDINARY_ITERATION.md)与[局部凝聚](MS_LOCAL_SQUARE.md)尝试在同一后继基数截面上给出全部迭代前提。原稿引理 9.3 直接引用文献的证明在[方阵篇 §§1–2](MS_SQUARE.md)。

在 SZ 的 Jensen 扩张子模型内工作，或按[局部凝聚 §1](MS_LOCAL_SQUARE.md)只在 $W$ 内用同一段 Jensen 序列。记 $\theta=\kappa^+$。取 $T\subseteq\theta$ 为 club，其中 $\tau>\kappa$，$J_\tau\prec J_\theta$，$J_\tau$ 的最大基数是 $\kappa$，且 $E_\tau=\varnothing$。只对 $\tau\in T$ 作表。先要求在每个成员处相容，最后一步才放宽为只在积点相容。

## 1　什么样的两行可以连起来

$N_\tau$ 是仍把 $\tau$ 当作 $\kappa$ 后继的最长初段，严格长于 $J_\tau$。取 $n$ 满足 $\rho_{n+1}(N_\tau)=\kappa<\rho_n(N_\tau)$，投射用序数高度计。$p_\tau$ 是相应标准参数。按 SZ 式 (15)–(16) 作如下选择。本文用[除子的小段](MS_DIVISOR_HULL.md)及[选取篇](MS_DIVISOR_TAIL.md)论证在本题的适用性。

* 有强除子时，从标准参数或 Dodd 参数取最短的可行底段 $q_\tau$，再对它取最大的可行 $\mu_\tau<\kappa$。最大值来自[同一底段的强除子集合闭且有界](MS_DIVISOR_TAIL.md)。SZ 所称的 pluripotent 段若无强除子，取末行临界点与整个 Dodd 参数。
* 有此选择时令 $\tau\in T^1$，用 $U_\tau=N_\tau(\mu_\tau,q_\tau)$，参数 $a_\tau=q_\tau$。这里允许只有原鼠结构，语言取相干结构的语言。其余 $\tau\in T^0$，用 $U_\tau=N_\tau$ 和 $a_\tau=p_\tau$。

记 $h_\tau(\xi)$ 为带参数 $a_\tau$ 的统一偏 Skolem 求值。$T^1$ 行取相干结构上的 $\Sigma_1$，$T^0$ 行取第 $n$ 个约化结构上的 $\Sigma_1$，包括到原结构的解码。用同一低配对把公式号及有限个小于 $\kappa$ 的输入压入 $\xi<\kappa$。健全性给出所有元素都能如此取得。

定义 $B_\tau$。要求 $\sigma<\tau$ 与 $\tau$ 属同类。普通行还要求次数和前鼠类型相同，另一类要求 $(\mu,|q|)$ 相同。须有图 $e_{\sigma\tau}:U_\sigma\to U_\tau$，临界点为 $\sigma$，把 $\sigma,a_\sigma$ 送到 $\tau,a_\tau$，保存相应的有界公式。普通零次行另要求该图保基数。这一项在[行的插值和极限](MS_SQUARE_ROWS.md)中由实际图给出。并要求对目标参数每个位置，像中有一份广义坚实性见证。这样的图至多一个，因为它固定 $\kappa$ 以下的输入，并把每次成功求值送到同输入的结果。不能要求指定的标准见证恰好在像内，图的保真程度不足以搬运这种规范性。见 SZ 第 61–63 页。

## 2　从几乎相容到处处相容

对 $\alpha<\beta$ 都在 $B_\tau$ 的情形，先暂不使用见证条件。把两个图在相关约化层上序数像的上界记为 $c_\alpha,c_\beta$。原鼠行按整个高度计算。图在这一层不共尾，否则由有界初等和共尾性得到对成功计算的反射，全部求值都来自源，违反图遗漏自己的临界点。

**像按包含递增。** 若 $c_\beta\le c_\alpha$，在 $U_\beta$ 中写 $\alpha=h_\beta(\xi)$。送到 $U_\tau$ 后其值仍为 $\alpha$，有一张落在 $c_\beta$ 以前的计算证书。选 $e_{\alpha\tau}$ 像中的更大层号，将“该层内有证书，值低于目标局部后继”按有界公式拉回。于是 $U_\alpha$ 中这次求值也成功，送上去必须等于 $\alpha$，与遗漏 $\alpha$ 矛盾。故 $c_\alpha<c_\beta$。交换两图的角色，每个在 $U_\alpha$ 中成功的输入都在 $U_\beta$ 中成功。因此
$$
 \operatorname{ran}e_{\alpha\tau}\subseteq\operatorname{ran}e_{\beta\tau}.
$$
若值本身高于约化层，要把“有值”写成约化层上存在一个见证的公式，再给见证加界。这正是 SZ 3.2 式 (20) 使用好 Skolem 函数的地方。此段对满足全部要求但缺见证条件的图也成立。

设 $m=\min B_\tau$，$\eta\in B_\tau$。则
$$
 B_\tau\cap\eta=B_\eta\cap[m,\eta).
 \tag{1}
$$
若 $\alpha\in B_\tau\cap\eta$，按上述包含取因子 $e_{\eta\tau}^{-1}e_{\alpha\tau}$。把在较小像中找到的广义见证沿第二张图拉回，其性质是相应层的全称性质。普通零次行的因子图仍保基数。若它把基数送到非基数，沿第二张图送出相应的坍缩，便违反原来较小行图的保基数性。故 $\alpha\in B_\eta$。反之，若 $m<\alpha\in B_\eta$，先复合到 $\tau$，其像包含 $e_{m\tau}$ 的像，因而含所需见证。等号 $\alpha=m$ 由 $m\in B_\tau$ 直接得到。

令 $B^*_\tau=B_\tau\cup B^*_m$，空行取空。每条递归链只下降有限次。证明 $\eta\in B^*_\tau$ 时 $B^*_\eta=B^*_\tau\cap\eta$。若 $\eta\le m$，由定义或对 $m$ 的归纳成立。若 $\eta>m$，式 (1) 给出 $m\in B_\eta$，由归纳 $B^*_\eta$ 在 $m$ 前恰为 $B^*_m$，在 $[m,\eta)$ 上按式 (1) 就是 $B_\tau\cap\eta$。沿链复合的图仍保持成功计算，并由唯一性相容。

## 3　闭尾段从何处来

要在本题取得 **SZ 3.5** 的结论。若 $\tau\in\operatorname{acc}T$ 且 $\operatorname{cf}\tau>\omega$，则 $B_\tau$ 的某段尾部在 $\tau$ 闭无界。证明先用[插值和直极限](MS_SQUARE_ROWS.md)取得放宽选择的闭无界集，再排除共尾多个不同的选择。

1. 普通行先放宽到允许源在 $T^1$。把初等壳的逆坍塌在局部后继以下的限制按 SZ 1.2 插值，再用[局部凝聚 §3](MS_LOCAL_SQUARE.md)认出较低行。零次时沿用保基数的图取直极限。由[完整切点篇](MS_WHOLE_CUT.md)只需被动与 A 型。
2. 若仍有共尾多个 $T^1$ 源，先固定参数底段长度，再取 $\mu$ 非降的共尾子列。[选取篇 §§1–4](MS_DIVISOR_TAIL.md)从这些源得到目标的除子。若它不强，小段本身在较大的坍塌中，故有属于较大壳的广义见证。将它送回一站，用像中见证界的上确界算出那站小段的缺失集合，违反强性。
3. 原鼠行先放宽到只要求目标指定的 $(\mu,|q|)$ 在源可用，不要求它在源已被选中。插值和直极限改用[原鼠凝聚](MS_PROTO_CONDENSATION.md)，其中 SZ 2.19–20 的两种目标共用一份移位计算。[公式换算篇 §4](MS_PROTO_FORMULAS.md)把强性化成对低函数取值的闭包。[低函数篇 §§2–3](MS_DOMAIN_CLOSURE.md)把一个初段的所有函数合成一张表，得到全部低迹的共同界。对这个界迭代 $\omega$ 步便得任意高的闭点。该篇 §§4–5 分别把闭性沿插值和直极限传给下一行。
4. 若在共尾多个源上实际选择不同，[选取篇 §§2、5](MS_DIVISOR_TAIL.md)使竞争者可取更大的 $\mu$。像普通行一样固定底段长度、取非降子列，得到目标中的竞争除子。[正反判定表](MS_DIVISOR_TESTS.md)把强性失败变成一张低函数的值。在较低行使用自己的低输入段作界，读回一份本应缺失的集合，得到矛盾。这一步给出 SZ 3.12 在本题的另一条候选证明。

令 $b_\tau$ 为 $B^*_\tau\cup\{\tau\}$ 中使 $D_\tau=B^*_\tau\cap[b_\tau,\tau)$ 在 $\tau$ 中闭的最小截点。空尾允许。若 $\eta\in D_\tau$，截到 $\eta$ 给出 $b_\eta\le b_\tau$。若严格小于，将较早的闭尾同 $D_\tau\cap[\eta,\tau)$ 拼接，接点 $\eta$ 也在后段，违反最小性。因此 $b_\eta=b_\tau$，$D_\eta=D_\tau\cap\eta$。对本节开头的 $\tau$，$D_\tau$ 仍无界。

## 4　缩短普通行只需记成功的编号

对 $\tau\in T^0$ 置
$$
 I_\tau=\{\xi<\kappa:h_\tau(\xi)\text{ 有值}\}.
$$
若 $\eta\in D_\tau$，则 $I_\eta\subsetneq I_\tau$。包含来自成功的向上保持。严格性可取在目标中算出 $\eta$ 的任一输入，若在源有值则 $\eta$ 落在图的像内。这个论证不必从目标中一个已有的值倒推源中同一输入有值。

若 $D_\tau$ 无界，则
$$
 I_\tau=\bigcup_{\eta\in D_\tau}I_\eta.
 \tag{2}
$$
先证各图在第 $n$ 个约化层上的像合起来共尾。否则所有像都被该层中同一个较小层界住。每个 $\alpha<\tau$ 都由某个 $\eta>\alpha$ 的源中一次成功求值得到。送上去以后，值是 $\alpha$ 且计算证书都在这个统一界内。若约化层高正是 $\tau$，仅看这些序数像便已矛盾。否则在约化结构内将输入限于 $\kappa$、值限于 $\tau$、证书限于该界，用有界分离取得偏满射 $\kappa\rightharpoonup\tau$，与 $N_\tau$ 中的后继性冲突。这是[有界见证不能坍缩后继](MS_APPROACHABILITY.md)的同一计算。现在给定任一成功输入，取一个像中层号超过其证书，用 §2 的有界反射即得式 (2)。

从 $t_0=\min(D_\tau\cup\{\tau\})$ 开始。若 $t_i<\tau$，置
$$
 \xi_i=\min(I_\tau\setminus I_{t_i}),\qquad
 t_{i+1}=\min\{\eta\in D_\tau\cup\{\tau\}:\xi_i\in I_\eta\}.
$$
极限步取上确界，到 $\tau$ 停止，记停前各项的集合为 $C_\tau$。

* $t_i$ 严增，极限仍在闭集 $D_\tau\cup\{\tau\}$ 内。早于 $\xi_i$ 且属于 $I_\tau$ 的号在 $t_i$ 已全部成功，到下一行还加入了 $\xi_i$。故 $\xi_i$ 严增，停前至多有序型 $\kappa$ 项。该估计对奇异 $\kappa$ 也成立。
* 若 $D_\tau$ 无界，式 (2) 排除从某个 $t_i<\tau$ 一步跳到 $\tau$。所以停前各项在 $\tau$ 闭无界。
* 若 $\gamma=t_j<\tau$，对每个 $i<j$ 都有 $\xi_i\in I_{t_{i+1}}\subseteq I_\gamma$。把目标从 $\tau$ 改成 $\gamma$，最小缺号仍是 $\xi_i$。由 $D_\gamma=D_\tau\cap\gamma$，首次补上它的行也不变，包括恰在 $\gamma$ 首次补上的情形。由归纳 $C_\gamma=C_\tau\cap\gamma$。

原鼠行直接取 $C_\tau=D_\tau$。按 SZ 第 66 页，同一行上的 $\mu$ 固定，图不共尾使末扩张子的定义域真包含，因而相应定义域高度 $\vartheta_\eta$ 严增，且 $\vartheta_\eta<\vartheta_\tau\le\mu^+\le\kappa$。这给出同样的序型界，也避免要求原鼠具有普通前鼠的全部分离性质。

## 5　把空行和有界行补齐

只需补 $\tau\in\operatorname{acc}T$ 的行。若 $C_\tau$ 有界，由 §3 其共尾度只能为 $\omega$。原行不可能是任何较高行在积点处的截面，因为那会使它无界。改取 $T\cap\tau$ 中严格递增共尾的 $\omega$ 项，它在 $\tau$ 内没有积点。于是所有需要的积点相容关系都保留。最后按[方阵篇 §3.1](MS_SQUARE.md)用 $T$ 的连续枚举取逆像，得全体非零极限行上的宽度一方阵。真实后继和无贯穿性的检验仍在背景中进行。
