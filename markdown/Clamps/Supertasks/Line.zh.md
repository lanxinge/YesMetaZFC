# 一条直线截出的差距

[标准模型专题](README.md) · [只看平面投影的版本](Arc.zh.md) · [不限重排的 Hilbert 空间版本](HilbertRange.zh.md)

## 完整结论

给一个可数坐标空间 $c_0$ 上的级数 $a$。对于重排 $\pi$，要求每个时刻 $n$，已读下标 $\pi[0,n)$ 在原序里至多为 $K$ 段。记 $S_K$ 为按范数收敛时全部极限，$P_K$ 为逐坐标收敛且极限仍在 $c_0$ 时的全部极限。同一排列要同时服务所有坐标。记

$$L(t)=(2,2t,0,0,\ldots).$$

对任意解析集 $A\subseteq[0,1]$，存在一条有理有限支撑、单项范数趋零的级数 $a$，满足

$$
S_2(a)=\{0\},\qquad L^{-1}[P_3(a)]=[0,1],\qquad L^{-1}[S_3(a)]=A.
$$

三个等号同时成立。参数 $t$ 在整条实轴上取值。特别地，选取一条合适的级数，**整个三段和集 $S_3$ 都是解析完全、非 Borel 的**。隐藏坐标的极限全部预先固定为零。只需在一条直线上沿连续映射取逆像，就能得到每一个 Baire 空间上的解析问题。

[Lean 截面定理](../../../MathlibBridge/LineSection.lean) 叫 `analytic_line_l`。同一文件的 `affine_l` 和 `line_injective_l` 验证所用的确实是仿射直线。[总定理](../../../MathlibBridge/LineComplete.lean) `complete_line_l` 同时断言整集的解析性、连续一一归约与非 Borel 性。

## 1　有限的表怎么填

每个候选块有一个数 $s_n\in[0,1]\cap\mathbb Q$、自然数序列 $w_n$ 和一个符号 $\sigma_n\in\{1,-1\}$。写入向量

$$
V_n=(1,s_n)\ \oplus\
  \sigma_n\sum_{d<n}\frac1{d+1}e_{d,w_n(d)} .
$$

每两个候选块之间另有三块独立的单位向量，各占一个只用一次的辅助坐标。块的编号从零开始计算，候选块恰在 $4\mid n$ 时出现。将任一块展开为 $n+1$ 份相同的 $V_n/(n+1)$ 和 $n+1$ 份相反项，先正后负。原序部分和是一列逐次从零上升到峰、再回到零的轨迹。

对于 $A\ne\varnothing$，取连续函数 $F:\mathbb N^\mathbb N\to[0,1]$，像为 $A$。一类候选从一张尾部稠密的见证表取 $w_n$，$s_n$ 以趋零的误差逼近 $F(w_n)$。每份见证在相邻的两个候选位置提供正负两份。另一类候选令 $w_n$ 为常值 $n$，$s_n$ 的每一尾部在极限意义下覆盖单位区间。若 $A$ 为空只保留第二类。详见[稠密表](../../../MathlibBridge/LineSource.lean)和[向量定义](../../../MathlibBridge/LineTable.lean)。

两段时只得零。若有非零极限，一切充分晚的时刻，当原前缀终点位于三个连续的辅助块间时，已读集合不可能恰为一个前缀。在这个区域按逆置换的局部极值计数，至少有一个完整辅助块被单调扫过，造成专用坐标绝对值达到一。每个辅助坐标的最终值却必为零，矛盾。详见 [Peak/Turns](../../../YesMetaZFC/Model/SetTheory/Supertasks/Peak/Turns.lean) 和 [Guarded_l.barrier_l](../../../MathlibBridge/PeakGuard.lean)。各块从中间向两边交替配对读取可达零。

## 2　相邻两峰之和收敛就够

取一列递增候选 $k_j$。若 $V_{k_j}+V_{k_{j+1}}\to Y$，则三段可以达到 $Y$。[读法](Arc.zh.md)保持两个峰，先逆向配对清空间隙，然后逐步撤去左峰，同时在右边引入下一峰。交接时读数为

$$(1-u)V_{k_j}+V_{k_{j+1}}+vV_{k_{j+2}},\qquad |u-v|\le1/(k_j+1).$$

与连续两次峰和的凸组合相差至多 $1/(k_j+1)$。证明见 [adjacent_l](../../../MathlibBridge/LineAdjacent.lean)。

对 $t\in A$，选 $w$ 使 $F(w)=t$，沿趋于 $w$ 的候选交替取正负号。每个固定深度的标记最终相消，更深的单个坐标高度一致趋零。相邻峰和按范数趋于 $L(t)$。对所有 $t\in[0,1]$，改取常值移动编号的候选即可逐坐标达到同一向量。见[两个实现方向](../../../MathlibBridge/LineAttain.lean)。

## 3　为什么不能一路更换互相抵消的见证

单独一个时刻的正负抵消允许任意编号。这里要利用相邻时刻只加入一项。

固定深度 $d$。充分晚时，三个区间的端点已经全部越过前 $d+1$ 块，且已读集包含零。有至多三个正端点、两个负端点。空段可用相同端点填补。读数写成

$$U(a)-U(b)+U(c)-U(e)+U(f),$$

其中 $U$ 为原序部分和，每个活动端点的第一坐标是 $[0,1]$ 中的某个重量 $\lambda$，另带一个编号和一个符号。辅助块的重量为零。见 [Peak/FullShape](../../../YesMetaZFC/Model/SetTheory/Supertasks/Peak/FullShape.lean)。

对每个编号 $j$，记 $M_j$ 为只计算该编号的第一坐标贡献，用区间端点原有的加减号。记 $D_j$ 为再乘上块的符号后所得的贡献，实际的 $(d,j)$ 坐标为 $D_j/(d+1)$。$M_j$ 只是证明中使用的分账，可等价地从所有已读项中只抽取属于该编号的第一坐标项。**一步对每个 $M_j$ 的改变至多为一。**

若部分和按范数趋于 $L(t)$，充分晚时有

$$\sum_jM_j>7/4,\qquad \sup_j|D_j|<1/16.$$

只在至多一个正端点出现的编号都满足 $M_j\le|D_j|$。因为它的正贡献只有一份，负端点的重量之和至少是扣除符号抵消时所需的修正。故 $M_j>1/16$ 需要占用至少两个正端点。至多一个编号有此资格。其余正端点涉及不超过三个编号，未在正端点出现的贡献非正。因此必有唯一编号 $j$ 满足

$$ M_j>3/2,\qquad M_i\le1/16\quad(i\ne j). $$

两档相差大于一。主导编号无法在相邻时刻更换。这个结论逐层成立，得到一个序列 $w(d)$。详见[有限不等式](../../../MathlibBridge/LinePanel.lean)、[分账](../../../MathlibBridge/LineColumn.lean)和[逐层稳定](../../../MathlibBridge/LineLocks.lean)。

## 4　读出同一个见证

[合并引理](../../../YesMetaZFC/Model/SetTheory/Supertasks/Velleman/Merge.lean) 给出任意晚的至多两段时刻。此时只有两个正端点。对每个固定 $d$，它们最终都必须带上编号 $w(d)$，否则该编号至多贡献一。按这些时刻读出的两个候选码都趋于同一 $w$，见[回落时刻](../../../MathlibBridge/LineReturn.lean)。

因此移动编号不可能继续占据这些端点，且两列输入值都趋于 $F(w)$。记这一时刻前两坐标为 $X,Y$，两个正端点的候选值为 $s_a,s_c$。端点重量的约束给出

$$|Y-(s_a+s_c)|\le 2-X.$$

由 $X\to2$、$Y\to2t$ 得 $t=F(w)\in A$。同一个不等式在仅逐坐标收敛时仍给出 $0\le t\le1$，完成两个必要方向。见[余量估计](../../../MathlibBridge/LineRecover.lean)和[截面定理](../../../MathlibBridge/LineSection.lean)。

## 5　强度和边界

取通用解析集的连续单射像作 $A$，如[圆弧说明第 7 节](Arc.zh.md)。连续逆像给出非 Borel 性，对所有解析集的归约给出下界。[可数连续读数的一般上界](../../../MathlibBridge/PeakRates.lean) 则给出解析性。这里不依赖非标准模型。$K=3$ 是对已读原下标集合的约束，放宽它可能改变和集。[另一份研究稿](HilbertRange.zh.md) 单独研究完全取消段数限制的情形。

已在下游 Mathlib 环境配置依赖后，从工作树根目录复验可用

```powershell
python markdown/Clamps/Supertasks/check_velleman.py --peaks --fresh --focus LineSection LineComplete
```
