# 泛 Baire 谓词与 $L(A,\mathbb R)$ 的决定性

[主定理](LReal.lean) 在仓库的纯隶属语言中证明

$$
 \mathrm{ZFC} + \text{一列严格递增的 }\omega\text{ 个 Woodin 基数及其上一个可测基数}
 \ \vdash\ \forall A\,\bigl(A\in\Gamma^\infty\to L(A,\mathbb R)\models\mathrm{AD}\bigr).
$$

## 调用入口

| 声明 | 用途 |
| --- | --- |
| `wd_ub_lar_ad_d` | 给出 `Project.Derives ZFCWoodinMeasurable Axioms.ub_lar_ad` |
| `ZFCWoodinMeasurable.models_iff_l` | 把理论的模型条件展开为 ZFC 与内部大基数见证 |
| `ub_lar_ad_axiom_sat_l` | 把结论闭句展开为对所有内部泛 Baire 集的模型论断言 |
| `wd_gamma_lar_ad_l` | 已知 `Gamma_infty_d hZF A` 时，得到 `lar_model_l hZF A` 满足 `Axioms.ad_axiom` |
| `wd_ub_lar_ad_l` | 已给实数族、柱拓扑和 `Ub_top_d` 见证时直接调用 |
| `wd_lr_ad_l`、`wd_lr_ad_d` | 取 $A=\varnothing$，分别得到原来 `Axioms.lr_ad` 的模型真值和形式推导 |

模型论定理允许外部非良基的背景模型。$\omega$、实数、有限局面和策略都在模型内部解释。
[泛 Baire 条件](../../Descriptive/UniversallyBaire.lean) 要求对任意内部拓扑空间及其到 $\omega^\omega$ 的连续映射，$A$ 的原像具有 Baire 性质。`ub_open_top_l` 在 ZF 中给出所有开集的实例，连续原像本身就可以用作开集，例外集取空。
[相对种子](../../InnerModel/Relative/LarSeed.lean) 取包含 $A$ 和 $\mathbb R$ 的最小传递集 $S$，再取相对 Jensen 并类 $L(S)$。
[AD 的相对化](../../InnerModel/Relative/PayoffQuerySound.lean) 量化这个并类中的全部收益集与策略。

## 谓词如何随实数返回

1. 对实数名字 $\tau$，记录每个条件迫使成立的有限前缀。在能读出实数的滤子空间上，以 $[p]=\{H\mid p\in H\}$ 为基，读取映射连续。
   [`Ub_top_d.decide_l`](../../Descriptive/FilterReading.lean) 用原像的 Baire 性质把例外集转化为一列稠密要求。每个条件都能加细到一侧，使满足这些要求的滤子读出的实数一致落在 $A$ 中或补集中。
2. 当 $A$ 非空时，[`Ap_name_d`](../../../Model/Forcing/Names/BairePredicate.lean) 收集实数族名字 $r$ 中被加细到正侧的条目。空谓词直接取空名字。固定 $r$ 的自同构也固定这个谓词名字 $\alpha$。
   [乘积上的配对名字](../../../Model/Forcing/Collapse/ProductBaire.lean) 同时记录 $\alpha$ 与 $r$，允许在固定两个参数的情况下应用齐性。
3. 设 $e$ 是返回嵌入，$H$ 是源泛型，$K$ 是 $e[H]$ 的上闭包。对源模型中的稠密集列 $D$ 以及每个内部 $n\in\omega$，取 $p\in H\cap D_n$。由 $e(n)=n$ 得 $e(p)\in K\cap e(D)_n$。同时 $e$ 固定所有内部有限前缀，因此两边读出同一实数。
   [返回滤子的判定](../../../Model/Forcing/Names/BaireReading.lean) 用这些命中性质证明正侧条目只读出 $A$ 中的实数。反向利用源泛型命中两侧判定集，使落在 $A$ 中的实数不可能被判到负侧。
   [`ap_background_image_l`](../../../Model/Forcing/Ground/BaireReturn.lean) 因而得到，若返回后的实数族为 $B^*$，则返回后的谓词恰为 $A\cap B^*$。这里不要求 $K$ 对整个目标模型泛型。

## 从反例到矛盾

- [相对收益呈示](../../InnerModel/Relative/PayoffModelMinimum.lean) 固定实数参数后选出最小坏序数码。[单行吸收](../Absorption/LarUpload.lean) 和 [正负查询](QueryTreeTruth.lean) 把传递见证送回同一个谓词和查询点。
- [双树公式](TwinTreeSyntax.lean) 在同一次小坍缩中给出覆盖。[双树胜策秩](TwinTreeRank.lean) 与 [查询的正确性](TwinTreeOutward.lean) 使正树投影与该收益逐点相同，从而排除固定参数的最小坏码。
- [正规测度尾迭代](../Absorption/MeasuredCounterPayoff.lean) 把这个排除句送到高度超过测试壳的末模型。[收益识别](../Absorption/MeasuredPayoffClose.lean) 再用一次谓词返回定理，在同一相对 Jensen 层上恢复原收益。胜策经实数编码传回，和原反例矛盾。
- [强完备性](../../../Model/SetTheory/ProjectCompleteness.lean) 把任意小模型上的结论转为原演绎系统中的推导。此证明直接用滤子空间构造谓词名字，无需假定已有表示 $A$ 的互补树。

## 核验

```powershell
lake --wfail build +YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LReal
```

```lean
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LReal

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.LargeCardinal

#check ZFCWoodinMeasurable.models_iff_l
#check ub_lar_ad_axiom_sat_l
#check wd_ub_lar_ad_d
#print axioms wd_ub_lar_ad_d
#print axioms wd_lr_ad_d
```
