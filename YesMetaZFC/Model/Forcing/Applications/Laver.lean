import YesMetaZFC.Model.Forcing.Applications.Laver.Presentation
import YesMetaZFC.Model.Forcing.Applications.Laver.Trace
import YesMetaZFC.Model.Forcing.Applications.Laver.GraphSpectrum
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal

/-! # 理想 Laver 力迫的可数近似与新鲜函数谱

* `Laver.Tree.approximation_l` 处理任意正则开查询族。
* `Laver.graph_spectrum_l` 在正则开完备化上以带权良基图给出一般理想的谱。
* `Laver.question_7_18_l` 取渐近密度零理想。
* `Laver.Tree.trace_segment_l` 将结果应用于实数与地面集合族的有限交编码。

上述声明在宿主层以良序表示序数。任意地模型的结论位于
`Internal.Laver`，其中 `general_l` 同时给出逐条件及泛型商结论，
`fresh_d` 和 `question_7_18_d` 给出原 ZFC 推导。参见
[证明和语义边界](../../../../markdown/FRESH_FUNCTIONS.md)。关于旧函数的精确命中集、
可定义预测和可计算饱和模型，见[标准截面处的分界](../../../../markdown/LAVER_NOVELTY.md)。
-/
