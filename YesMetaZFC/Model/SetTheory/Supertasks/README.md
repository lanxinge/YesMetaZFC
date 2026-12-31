# 标准无限操作与有限见证

[中文研究稿](../../../../markdown/Clamps/Supertasks/README.md) · [标准导入入口](../Supertasks.lean)

标准入口只用外部自然数、有限词、函数和显式收敛条件。最后的模型论应用单独导入。

## 清空、截止时间与极限

- [WitnessBound](WitnessBound.lean)　逐项期限和紧性
- [Urn](Urn.lean)　罐子容量与可达集合
- [Hotel](Hotel.lean)　逐客极限的空缺集合
- [SingleUrn](SingleUrn.lean)　暂留球与清空
- [EventCode](EventCode.lean)　换球事件的序列编码
- [UrnTree](UrnTree.lean)　有限检验与无限枝
- [UrnDeadline](UrnDeadline.lean)　清空与共同期限
- [UrnCost](UrnCost.lean)　期限表和逐点支配

## 真假、描述复杂度与稀疏时刻

- [Yablo](Yablo.lean)　向前引用方程与逃离的后继
- [TruthTree](TruthTree.lean)　每个核与树枝的对应
- [PlanComplexity](PlanComplexity.lean)　Baire 空间的闭投影及非 Borel 对角集
- [UrnAnalytic](UrnAnalytic.lean)　一球日程的解析集分类
- [Calendar](Calendar.lean)　例外位置的关口与嵌入
- [SparseTime](SparseTime.lean)　稀疏轮次的完整分界
- [BoundedClass](BoundedClass.lean)　闭集、可数闭并及预定期限表

## 时钟与概率

- [Lamp](Lamp.lean)　稳定轨迹的可数闭并分类
- [LampFlips](LampFlips.lean)　持续振荡的解析分类
- [CommonProcess](CommonProcess.lean)　用同一串开关决定分房、取球和灯号
- [DyadicClock](DyadicClock.lean)　二分运动、亮灯比例与跳变界
- [FairTree](FairTree.lean)　公平二叉树的路径支撑与有限层均值

## 掩码与可区分性

- [MaskBalance](MaskBalance.lean)　有限颜色内的交替计数
- [MaskStrategy](MaskStrategy.lean)　可数次自适应测试和共同解码掩码
- [MaskEnergy](MaskEnergy.lean)　离散平方和估计
- [MaskSigns](MaskSigns.lean)　任意截断前缀的内积界
- [MaskCandidates](MaskCandidates.lean)　固定精度下的候选数
- [MaskCover](MaskCover.lean)　充分掩码族与 EDfin 星覆盖的双向变换

## 期限表的层级与终态编辑

- [TaskBounds](TaskBounds.lean)　有限见证任务与逐项上界
- [TaskTree](TaskTree.lean)　无可数期限覆盖时嵌入 Baire 树
- [TaskRepresentation](TaskRepresentation.lean)　期限表代价及闭投影的实现
- [TaskClassification](TaskClassification.lean)　闭集、可数闭并、解析集的层级
- [Beacon](Beacon.lean)　信号例子实现真正的中间层
- [EditUrn](EditUrn.lean)　保留指定轮次的必要充分条件
- [UrnSlack](UrnSlack.lean)　新增永久球与未来可用量
- [UrnRelay](UrnRelay.lean)　一次清空歧义蕴含全部解析复杂度
- [UrnClassification](UrnClassification.lean)　清空期限表只有单表和不可数两侧

## 指定观测时刻的历史模仿

- [UrnPaste](UrnPaste.lean)　有限交换拼接与误差界
- [UrnUniversal](UrnUniversal.lean)　共同模仿可数目标与预定前缀
- [SparseRepair](SparseRepair.lean)　用平方数轮次修复终态
- [PartialSelector](PartialSelector.lean)　部分选择子和 EDfin 的星一致数
- [IsolatedSelector](IsolatedSelector.lean)　保证相邻观测段不会互相覆盖
- [UrnScales](UrnScales.lean)　可变长度的有限记录
- [Imitate](Imitate.lean)　把局部命中拼成一条合法日程
- [ImitationCost](ImitationCost.lean)　循环位移与临界规模下界
- [FixedTargets](FixedTargets.lean)　换成固定日程与任意稀疏的分列时刻表

## 下密度基数的零端点

- [GammaScale](GammaScale.lean)　各精度共用的无交区间
- [GammaHit](GammaHit.lean)　逐排命中与共同下密度零
- [GammaCube](GammaCube.lean)　二进制词空间的整数求和
- [GammaList](GammaList.lean)　稀少关系与有限候选数
- [GammaRates](GammaRates.lean)　整数指数增益估计
- [GammaBalls](GammaBalls.lean)　适用于任意精度的有限词表
- [GammaPartition](GammaPartition.lean)　任意前缀中提取完整低一致率段
- [GammaTuples](GammaTuples.lean)　固定宽度的候选表压成一个函数
- [GammaEndpoint](GammaEndpoint.lean)　有理正阈值与零阈值的共同见证等价
- [GammaResidues](GammaResidues.lean)　二次猜余数与对偶基数等价
- [GammaBatch](GammaBatch.lean)　把同一排分配给多个目标
- [GammaCountable](GammaCountable.lean)　每张可数清单由同一个成员覆盖
- [GammaCofinality](GammaCofinality.lean)　两端点基数共尾数不可数

## 同时覆盖层级与指定位置的修改

- [GammaPairs](GammaPairs.lean)　逐个覆盖可与成对覆盖分离
- [GammaQuota](GammaQuota.lean)　按指定方向补足一致位
- [GammaSimultaneous](GammaSimultaneous.lean)　每个有限阶差距与可数阶差距
- [GammaExclude](GammaExclude.lean)　按允许位置的秩同时排除多个方向
- [GammaKeep](GammaKeep.lean)　可保留方向与精确交运算
- [GammaSpectrum](GammaSpectrum.lean)　任意向下封闭族的最小实现规模
- [GammaWindow](GammaWindow.lean)　固定位置权限时能得到的全部编号集
- [GammaPressure](GammaPressure.lean)　能改变一次判定就能在共同起点上任意指定答案
- [GammaScales](GammaScales.lean)　乘法区间与分段有界隙的二进制块判据

## 自由比较时刻与固定终态

- [UrnFreedom](UrnFreedom.lean)　可选轮次和任意历史间误差上界
- [UrnSwitches](UrnSwitches.lean)　由相邻交换嵌入二进制列
- [UrnRecords](UrnRecords.lean)　编码随观测时长变化的整张表
- [UrnCopy](UrnCopy.lean)　用二次命中产生精确终态的日程
- [UrnFreeCost](UrnFreeCost.lean)　固定终态后的两个临界基数

## Cantor 空间中的上多孔性

- [UpperPorosity](UpperPorosity.lean)　柱集、上多孔和有限集合清单
- [PorousRows](PorousRows.lean)　遗漏整项推出一步孔的可数覆盖
- [PorousResponses](PorousResponses.lean)　同时选定所有有限前缀的可用位置
- [PorousStep](PorousStep.lean)　逐次离开闭包和保护其他前缀
- [PorousFusion](PorousFusion.lean)　无限拼接与问题 4.5 的表判据
- [PorousIdeals](PorousIdeals.lean)　P 理想与 ω-hitting 特例
- [PorousMatching](PorousMatching.lean)　跨行抽稀与剩余位置配对
- [PorousPlacement](PorousPlacement.lean)　把每行放在固定间距的位置上
- [PorousReorder](PorousReorder.lean)　问题 4.5 的单一置换判据
- [PorousLower](PorousLower.lean)　普通孔与固定孔长的分类
- [PorousTall](PorousTall.lean)　统一孔长与非稠密理想

## 单侧到达界下的级数重排

- [ArrivalOrder](ArrivalOrder.lean)　逐个填充递增的有限集合
- [ArrivalSums](ArrivalSums.lean)　序交换群中的有限和、部分和与重排
- [ArrivalSlack](ArrivalSlack.lean)　从合法排列读出未来最低余量
- [ArrivalStock](ArrivalStock.lean)　严格降和产生任意晚的同号质量
- [ArrivalTrim](ArrivalTrim.lean)　扣除上一批保留项已占用的名额
- [ArrivalHarvest](ArrivalHarvest.lean)　合并得到可长期保留的无界子列
- [ArrivalRelease](ArrivalRelease.lean)　形成并维持指定质量的待取项
- [ArrivalShift](ArrivalShift.lean)　使重排和发生指定的单侧偏移
- [ArrivalClassification](ArrivalClassification.lean)　单点、半直线和整条实线的分类
- [ArrivalEnvelope](ArrivalEnvelope.lean)　最大前缀计数
- [ArrivalWeights](ArrivalWeights.lean)　单调权重下的最大质量
- [ArrivalAlternating](ArrivalAlternating.lean)　相邻权重可比时的两侧等价
- [ArrivalDyadic](ArrivalDyadic.lean)　二分尺度的质量估计
- [ArrivalCondensation](ArrivalCondensation.lean)　调和级数的余量判据

## Velleman 问题与配对读数

- [Velleman/Basic](Velleman/Basic.lean)　双份读取时刻、局部和与振幅
- [Velleman/Width](Velleman/Width.lean)　相邻记录的变化次数
- [Velleman/Changes](Velleman/Changes.lean)　片段上的净变化与单侧完整读取
- [Velleman/Extraction](Velleman/Extraction.lean)　由大幅变化提取两端时刻齐次的子段
- [Velleman/Span](Velleman/Span.lean)　完整读取的最短时窗
- [Velleman/Windows](Velleman/Windows.lean)　一次外部操作能打断的时窗个数
- [Velleman/ThreeValues](Velleman/ThreeValues.lean)　三个离散值之间的过渡估计
- [Velleman/Restriction](Velleman/Restriction.lean)　用后段在特定时窗内的稳定性控制前段
- [Velleman/Induction](Velleman/Induction.lean)　对可用边界数归纳的有限主引理
- [Velleman/Scale](Velleman/Scale.lean)　振幅的二分尺度
- [Velleman/Intervals](Velleman/Intervals.lean)　单个节点的区域及其拼接
- [Velleman/Construction](Velleman/Construction.lean)　递归插入足够多次往返
- [Velleman/Path](Velleman/Path.lean)　步长趋零并具有嵌套振荡的曲线
- [Velleman/Limit](Velleman/Limit.lean)　有界宽度下柯西读数趋于零
- [Velleman/Pairing](Velleman/Pairing.lean)　两列原位置和置换的读取时钟
- [Velleman/Readout](Velleman/Readout.lean)　由原序的变化次数控制配对宽度
- [Velleman/Blocks](Velleman/Blocks.lean)　原序分块和配对布局
- [Velleman/Synchronous](Velleman/Synchronous.lean)　发散的原序与趋零的同步读取
- [Velleman/Singleton](Velleman/Singleton.lean)　有界区间数下的单点和集
- [Velleman/Summation](Velleman/Summation.lean)　有限分部求和与有理项保持性
- [Velleman/Pulses](Velleman/Pulses.lean)　构造检测过多变化的测试级数
- [Velleman/Preservation](Velleman/Preservation.lean)　保持性等价于有界变化与有理项结论
- [Velleman/Transfer](Velleman/Transfer.lean)　同步读取对一般有序群的保和恒等式
- [Velleman/Runs](Velleman/Runs.lean)　有限已读集的区间分量与时序断点
- [Velleman/Pace](Velleman/Pace.lean)　与级数无关的慢时间表
- [Velleman/Play](Velleman/Play.lean)　随时表读取新项并跳过已读项
- [Velleman/Tracking](Velleman/Tracking.lean)　删去例外项后逐时刻相等
- [Velleman/Merge](Velleman/Merge.lean)　任意晚的时刻可以省去一个区间
- [Velleman/SparseTests](Velleman/SparseTests.lean)　稀疏位置在已读区间中至多各占一点
- [Velleman/Batches](Velleman/Batches.lean)　无界段数亏损时的统一测试次序
- [Velleman/Align](Velleman/Align.lean)　有界亏损只需有限交换
- [Velleman/Epochs](Velleman/Epochs.lean)　把亏损下界传到所有更晚时刻
- [Velleman/FiniteFill](Velleman/FiniteFill.lean)　向有限历史添加一个区间并补齐剩余目标
- [Velleman/ReturnStep](Velleman/ReturnStep.lean)　每轮保留下一次加入区间的余地
- [Velleman/Returns](Velleman/Returns.lean)　拼接置换与检查时刻的两项和式
- [Velleman/Compression](Velleman/Compression.lean)　按有效项次序压缩零项
- [Velleman/Expansion](Velleman/Expansion.lean)　按目标顺序展开有限包
- [Velleman/BlockWidth](Velleman/BlockWidth.lean)　压缩不增加段数，展开至多多一段
- [Velleman/Weave](Velleman/Weave.lean)　正负两列分别有序的交错读取
- [Velleman/SortFirst](Velleman/SortFirst.lean)　只调整有限前缀满足段数上限
- [Velleman/Front](Velleman/Front.lean)　交错次序的部分和
- [Velleman/ThreeRuns](Velleman/ThreeRuns.lean)　相邻正负块只需两段或三段

## 三段交接与解析集

- [Peak/Link](Peak/Link.lean)　有限历史与无限拼接
- [Peak/Drain](Peak/Drain.lean)　从右到左逐块消去空隙
- [Peak/Shift](Peak/Shift.lean)　两份峰值的三段交接
- [Peak/Endpoints](Peak/Endpoints.lean)　有限区间端点求和公式
- [Peak/Turns](Peak/Turns.lean)　逆排列的局部极值和两段障碍
- [Peak/FullShape](Peak/FullShape.lean)　三段日程在每个充分晚的时刻都有五个端点表示

## 额外的模型论应用

- [PairUrn](PairUrn.lean)　奇数轮最小编号与标准系统上的相对理想
