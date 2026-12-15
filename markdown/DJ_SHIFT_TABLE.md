# 把统一的低序数求值表送回 K

本篇封闭[单测度鼠分支](DJ_MOUSE_LIFT.md)的最后一步。设 $V$ 中没有带可测基数的真类内模型，$\Theta$ 为不可数正则基数，$F$ 是 $\Theta$ 上的 club 滤子。记 $W=J_b[F]$，$W^+=J_{b+1}[F]$。下面先给出可独立使用的纸面引理，然后说明它为何适用于[有限项图](DJ_EM_DIAGRAM.md)。

## 1　有界输入上的一个存在式足够

**引理 1.1。** 设 $X=J_a[U]$ 是临界点为 $\Theta$ 的实际可迭代单测度层，$U$ 是实际测度迹。固定 $p\in X$，$\gamma<\Theta$ 和带谓词语言的一条 $\Sigma_1$ 公式 $\varphi$。则
$$
 T=\{(\xi,\zeta)\in\gamma^2:(X,\in,U)\models\varphi(\xi,\zeta,p)\}\in K.
 \tag{1.1}
$$
更一般地可用 $\Theta^2$ 作上界。这里特意不要求 $p$、$X$ 或 $U$ 属于 $K$。

**证明。** 由 [`Dj_iterable_d.ambient_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/ClubAmbient.lean) 取得更大的正则点、实际迭代箭头 $e:X\to X'$、目标迹 $U'$ 和承载层 $\Lambda$，其中 $X',U'\in\Lambda$。从 `leg` 读出原迭代历史。用 [`Dj_history_d.formula_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/MeasureHistoryElementarity.lean) 取该历史箭头的带谓词 $\Sigma_1$ 双向保持，用 [`fixed_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/MeasureHistoryCritical.lean) 固定 $\Theta$ 以下的每个序数。于是
$$
 (\xi,\zeta)\in T\ \longleftrightarrow\
 (X',\in,U')\models\varphi(\xi,\zeta,e(p)).
$$
在 $\Lambda$ 中，右式已是有界式。每个原来无界的量词现在以 $X'$ 为界，谓词读作属于 $U'$。参数 $e(p)$ 由传递性属于 $\Lambda$，$\Theta\in\Lambda$，故可形成 $\gamma^2$ 并作[有界分离](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateSeparation.lean)。得到 $T\in\Lambda$。最后使用 [`Dj_ambient_d.low_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/ClubAmbient.lean) 的二元关系分支，得到 $T\in K$。$\square$

此处迭代箭头要能**反射** $\varphi$。仅有 `Dj_base_d` 的 $\Delta_0$ 图，在第二个等价方向不足。这个论证也没有调用 [`Dj_stage_d.successor_core_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoverExclusion.lean)，后者还要求临界点处的全部 $K$ 低关系已经在源层中。

## 2　为什么取一次宏后继

若 $\Theta\in W$，且 $W$ 上已有 [`Fs_layer_d`](../YesMetaZFC/Model/SetTheory/EM/ShiftLayer.lean) 的有限支撑移位，则 [`fs_step_iterable_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/ShiftSurvival.lean) 给出 $W^+$ 上的实际测度迹 $U^+=F\cap W^+$ 和 `Dj_iterable_d`。此时可以对 $X=W^+$ 使用引理 1.1。这样做的收益是 $W$ 自身在 $X$ 中，$F\cap W$ 也在其中。能够在一个公式里量化整层和层内有限运算的结果。

若 $\Theta\notin W$ 且 $\mathrm{Ord}\cap W=\Theta$，则 $b=\Theta$。因为 $\omega\cdot\Theta=\Theta$ 而左乘 $\omega$ 在序数上严格递增。此时不能用 `Fs_layer_d.index`。单测度分支另有共同可迭代层，取 $\Theta$ 时使它严格超过该层在 $V$ 中的大小。由 [`regular_iterate_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/LowerClub.lean) 得一个在 $\Theta$ 上以 $F$ 为谓词迹的可迭代层。它含 $\Theta$，所以宏层号至少 $\Theta+1$。由 [`initial_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/MeasureInitial.lean) 截到 $\Theta+1$，得到同样的 $W^+$ 与 $U^+$。

## 3　统一的有限计算证书

在 $W$ 上解释程序。普通运算使用 $W$ 上的规范读法，新点测试用嵌套的 club 量词，返回运算按[有限项图 §3](DJ_EM_DIAGRAM.md)的等值测试解释。对不来自实际项图的输入，也可以一律按此定义求值。若没有唯一的成功返回值，规定为失败。只在证明实际输入保持时才用到它的齐性。

**引理 3.1。** 对给定有限参数列 $\vec p\in W^{<\omega}$，存在一条固定的带谓词 $\Sigma_1$ 公式在 $(W^+,\in,U^+)$ 中读出任意合法有限程序码、有限实参列及输出的求值关系。公式的长度不随所读程序的长度增长。

**证明。** 用一个存在量词交出语法树、各节点的有限元关系表和核对这些表所需的中间集合。把树按子节点在前的顺序列成有限表。各行同时记录其自由变量位置、元数和标签。要求输入表覆盖**全部**相应的 $W^k$。在结果证书中附上从空列到 $W^k$ 的逐次乘积历史，按坐标核对每一次配对和投影。这样不用量化 $W^+$ 中所有集合来表达“无遗漏”。

* 等号、隶属、布尔运算、参数代入和有限复合均在已给出的表上有界核对。最小选值用 $W$ 上的规范序和对 $W$ 元素的量化，同时核对失败情形。
* 基本规范序和规范 $\Sigma_1$ 选值使用它们在 $W$ 上的固定定义。若含内部有界公式码，可把相应子式的真值表一起交出。量词仍对 $W$ 或给定的成员集合有界。
* 对一个 $Q$ 节点，把各参数行的真纤维 $S_{\vec x}\subseteq\Theta$ 及其标签图列入证书。核对 $S_{\vec x}$ 的每个成员均由该行给出，且 $\Theta$ 上的每个真点均在其中。该行的新真值恰为 $U^+(S_{\vec x})$。多变量时附上逐次消元的有限历史。$R$ 节点先计算输出与给定序数相等且小于第一点的表，再做这套消元，最后检验唯一值或失败。

**存在性**来自 $W^+$ 对 rud 及谓词切取的闭性。对给定程序逐行形成有限幂、图、纤维、按谓词切取后的真纤维族和反向投影。每一行是 $W^+$ 的元素，有限多行再组成一份证书。**正确性与唯一性**对给定语法树按内部有限次序归纳。核对条件全部有界，惟一额外谓词是 $U^+$ 对已出示的纤维的判定。因而总读法为 $\Sigma_1$。$\square$

把任意有限长度的程序求值视为 $W$ 上的一条固定普通一阶公式，可能错误地得到一个全真理谓词。上述做法只在 $W^+$ 中存在量化**一份**计算证书，从未要求 $W^+$ 含全部程序的总表。

## 4　把全体项的低输出合成一个集合

设 $\tau<\Theta$ 为无限极限序数，$l<\tau$，$\vec p$ 是 $W$ 中的一组有限参数。目标是在 $K$ 中同时得到所有从 $l$ 以下的有限序数列与 $\vec p$ 算出的、严格低于 $\tau$ 的序数。

先在纯 $J_\Theta$ 取一张配对单射 $\pi:\tau^2\to\tau$，见 [`ja_square_into_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateOrdinalCompression.lean)。$J_\Theta$ 在 $W$ 中按纯层计算，因为 $\Theta$ 以下的每个层都没有含 $\Theta$ 的 club 的成员。故 $\pi\in W$，又由 [`dj_core_of_single_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CoreUniverse.lean) 的可构造分支有 $\pi\in K$。将有限程序码 $a$ 和实参列 $s$ 用带长度的迭代配对编成一个 $\xi<\tau$。这个编码单射并可在两端用同一张图解码。

在 $\tau^2$ 上定义
$$
 G(\xi,\zeta)\iff
 \exists a,s\quad \xi=\operatorname{code}_\pi(a,s),\
 s\in l^{<\omega},\
 a^W(s,\vec p)=\zeta .
 \tag{4.1}
$$
允许再限制程序的等级。长度、合法性、编码和计算过程均由一份有限证书读出。引理 3.1 与引理 1.1 给出 $G\in K$。这是**一张偏函数图**。其所有输出都在 $K$ 中，输入不同可以给出相同的输出。

若 $y\in K$、$|y|^V\le\mu$、$y\subseteq l$，在 $K$ 内取
$$
 Z=\{\zeta<\tau:\exists a\in\omega\ \exists s\in y^{<\omega}\
           G(\operatorname{code}_\pi(a,s),\zeta)\}.
$$
按固定的自然数语法编号读 $a$。$K$ 与 $V$ 对有限列一致，所以 $\lvert Z\rvert^V\le\aleph_0\cdot\mu^{<\omega}=\mu$。这个计算只用 $G,\pi,y$ 及序数作参数。即使 $\vec p$ 不在 $K$ 中，$Z$ 仍在 $K$ 中。

**下一步 Lean 证明的取舍。** 先实现引理 1.1 并把两次固定和相对化的方向写明。再用真值表的存在唯一性实现引理 3.1，一次处理参数纤维的全域性。最后由 `obtainₛ` 取表示图，按函数值单值性估计大小。这比证明“提升的整个高层属于 $K$”所需的结论小得多。
