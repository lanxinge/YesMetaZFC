# 把内模型的存在性归约到一个序数关系

[推论 1.5](MAD_INNER_MODELS.md) 和[覆盖证明](DJ_COVERING.md)用到“存在一个有某大基数的真类内模型”。仓库的 [`Im_class_d`](../YesMetaZFC/SetTheory/InnerModel/ClassComposition.lean) 除了包含所有序数，还要求 [`Rc_def_d`](../YesMetaZFC/SetTheory/InnerModel/RankClass.lean) 所列的定义式与秩截面。下面说明在可测与 Woodin 这两个目标上可以怎样得到这些见证。整个推导只用集合编码。它不声称任意给定的内类本身都是可定义的。

## 1　保留指定的传递集合

设 $N$ 是给定背景 $V$ 内的传递 ZFC 类模型，含所有序数，成员关系取自 $V$。形式化时也可用 [`Im_d`](../YesMetaZFC/SetTheory/InnerModel/TransitiveClass.lean) 的单射 $e$ 识别其像。设 $T\in N$ 传递。则存在 $N$ 中的序数 $a$ 和 $a$ 上的关系 $R$，使
$$
 T\in J[R]^V,\qquad J[R]^V=J[R]^N\subseteq N.
 \tag{1}
$$

**证明。** 在 $N$ 里选双射 $f:a\to T$。在 $a$ 上定义 $i\,R\,j\iff f(i)\in f(j)$，得到实际的隶属坍塌码。$R$ 及图 $f$ 都是 $V$ 中的集合，[`wc_pullback_l` 与 `wc_image_l`](../YesMetaZFC/SetTheory/InnerModel/OrdinalPresentation.lean) 对应这两步。

令 $W=J[R]^V$。所有序数都在 $W$ 中。因为 $a^2$ 可在包含 $a$ 的层内作出，按谓词切取便得到 $R$ 自身，见 [`ja_relation_self_l`](../YesMetaZFC/SetTheory/InnerModel/DoddJensen/CorePredicateSeed.lean)。$W$ 内对同一关系作良基坍塌，外部已有坍塌图，故良基性向下成立。由递归唯一性，两次坍塌的像都是 $T$，即 [`wc_recover_l`](../YesMetaZFC/SetTheory/InnerModel/OrdinalPresentation.lean)。

对任意序数 $b$，在 $N$ 中作 $J_b[R]$，以成员满嵌入送出其历史，按 `Ja_value_d.image_l` 和 `ja_value_unique_l`，目标就是 $V$ 的 $J_b[R]$。所有序数均有原像，取并即得式 (1)。$W$ 的传递真类、定义性与 ZFC 分别由 [`ja_class_l`](../YesMetaZFC/SetTheory/InnerModel/ClassComposition.lean) 和 [`ja_model_zfc_l`](../YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateModel.lean) 给出。$\square$

若取 $T=V_\theta^N$，则 $T\subseteq W\subseteq N$，所以两模型在 $\theta$ 以下的整个秩段相同。这个结论不要求 $V_\theta^N=V_\theta^V$。

## 2　可测基数只需保留测度及其域

设 $N$ 中 $\kappa$ 有非主 $\kappa$ 完备超滤 $U$。可取 $T=V_{\kappa+2}^N$，因为 $U\subseteq\mathcal P^N(\kappa)$，故 $U\in T$。更小的选择是取含 $\kappa,U$ 的传递闭包。由式 (1)，$\kappa,U\in W$。若 $W$ 有把 $\kappa$ 压小的图，$N$ 中也有，故 $\kappa$ 在 $W$ 仍是基数。

对 $W$ 中任一 $x\subseteq\kappa$，$N$ 内的二择对同一 $x$ 和同一补集成立。主点和交集的判断只读取 $U$ 的成员。对 $W$ 中任一 $\xi<\kappa$ 及 $f:\xi\to U$，$N$ 中的交集见证 $r\in U$ 由传递性已在 $W$，逐点交等式不变。故 $W$ 满足 [`Measurable_d` 与 `Ed_complete_d`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean)。

## 3　Woodin 的直接保留与只取 $V_\Delta$ 的改进

此处用 [`Woodin_d`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean) 的正式定义。若 $N$ 中 $\Delta$ 是 Woodin，取 $X=V_\Delta^N$，$T=V_{\Delta+1}^N$。于是 $X\in W$，$V_\Delta^W=X$，且所有 $N$ 中的 $X$ 子集都在 $W$。$\Delta$ 的正则性向下保持。对于 $\lambda<\Delta$，两端的 $\mathcal P(\lambda)$ 相同，$N$ 中任何把它编号到某个小于 $\Delta$ 的序数上的图，秩都低于 $\Delta$。因此强极限性也保持。

取 $W$ 中任意 $A\subseteq X$，在 $N$ 中取同时适用于所有 $\nu<\Delta$ 的 $\kappa$。给定 $\nu$，展开 `Wd_witness_d` 得到 $Y,B,j,V_\nu,j(\kappa)$。逐个检查这些对象。

* $Y\subseteq X$，$B\subseteq Y$，从而 $Y,B\in W$。$\Delta\subseteq Y$ 在两边相同。
* $j$ 是从 $X$ 到 $Y$ 的真实图。因 $\Delta$ 是极限，$X$ 对 Kuratowski 有序对闭合，故 $j\subseteq X$，于是 $j\in W$。不需要把 $j$ 本身误放进 $X$。
* $V_\nu$ 在两模型中相同。临界点的移动和逐点固定、$\nu<j(\kappa)$、$V_\nu\subseteq Y$ 以及谓词在 $V_\nu$ 上的一致性都可逐成员读回。
* 在 $W$ 内重新构造两个结构的关系码，由 [`reflect_spred_emb_l`](../YesMetaZFC/Model/SetTheory/Embedding/Reflect.lean) 把带谓词的初等性从 $N$ 读回 $W$。这保留整个内部公式域，不以只检查外部标准公式代替。相关的秩界计算可对照 [`Woodin_d.rank_l`](../YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinInitial.lean)。这里直接在 $W$ 中作证，不假设 $V_{\Delta+1}^N$ 满足 ZF。

保留同一 $\kappa$ 后对每个 $\nu$ 重用上述见证，得 $W\models$“$\Delta$ 是 Woodin”。$\square$

**更小的参数。** 上面直接保留整份原见证。若只给 $V_\Delta^N$ 编码，已经有 $V_\Delta^{J[R]}=V_\Delta^N$ 且 $J[R]\subseteq N$。对每份 $A\in J[R]$ 用原见证在 $N$ 中导出[秩小于 $\Delta$ 的测度片](MS_WOODIN_RANK.md)，再在 $J[R]$ 中重建所需见证。这只需要该篇 §§3–5，且可用于没有全体 $\Delta$ 子集作为一个集合的高段。高段替代真类时还须证明该篇 §2 的低集合包含。

## 4　对形式化接口的后果

对这两种性质，任一真类内模型见证都可替换成某个带序数关系参数的 $J[R]$。反向直接取 $J[R]$。所以在对象层可以对 $a,R$ 和基数见证作集合量化，把固定的大基数公式相对化到 `Ja_member_d R`。无须在反射表中放一条量化任意 Lean 结构的元层否定式。

这个归约只简化**存在性**。它不把找到的 $J[R]$ 认作 $K_{\rm DJ}$ 或 $K_{\rm JS}$，也不自动给出正确的后继、迭代策略或方阵。若外部使用另一种 Woodin 定义，仍须接上该定义与 §3 的 $A$-strong 刻画之间的证明。
