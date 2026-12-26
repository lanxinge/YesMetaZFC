# 实数吸收与高度提升

本目录按依赖次序组织相关定义、构造与证明。公开声明保留原命名空间，调用时直接导入下列模块。

| 模块 | 数学内容 |
| --- | --- |
| [BranchGeneric](BranchGeneric.lean) | 7.23 辅助树的有限非反驳条件；实际名字值与泛型共尾条件上的非反驳；积共尾非反驳给出函数名字的真实坐标值；7.23 辅助树的实际构造 |
| [CounterHeight](CounterHeight.lean) | 同一次高度吸收中的原参数决定性；从原反例构造超过测试壳高度的固定参数决定模型 |
| [CounterLimit](CounterLimit.lean) | 原反例与原可数源进入同一个完整吸收运行；原吸收极限到真实返回目标的复合；反例吸收列的备用 Woodin 与真实返回极限 |
| [CounterPayoff](CounterPayoff.lean) | 原反例收益在高派生模型中的实际识别 |
| [FrameStart](FrameStart.lean) | 空滤子列上的实际初始吸收；由实际 Woodin 序列构造第一个吸收帧 |
| [GroundPlay](GroundPlay.lean) | 指定实数、泛型与共尾枚举的原历史；指定实数与小泛型的实际无限原对局；同一原对局的小条件列在给定泛型中逐尾共尾；原幂集计数证书驱动给定泛型的专用对局 |
| [Guard](Guard.lean) | 旧非反驳关系的集合编码；辅助应答的内部有限不变量 |
| [HeightPreserve](HeightPreserve.lean) | 原 7.23 吸收扩张的背景传递呈示与真实序数；被原 7.23 吸收的良序实数给出严格高度下界；一次原 7.23 运行超过任意指定背景可数序数；同一次高度吸收保留原全乘积和派生实数族 |
| [Limit](Limit.lean) | 实际无限吸收运行的整列外层相容历史；吸收列的实际传递直接极限及原全乘积 |
| [Links](Links.lean) | 吸收队列的实际模型与返回列；带完整模型历史的二十六项吸收状态；实际吸收机器的单一集合记录及转移公式；从原机器记录收集历史坐标 |
| [MeasuredStart](MeasuredStart.lean)、[MeasuredRealLimit](MeasuredRealLimit.lean) | 从可测基数取得携带正规测度的高层壳；同步复制每轮返回图；识别吸收极限处的低秩限制与原实数迹 |
| [MeasuredTail](MeasuredTail.lean)、[MeasuredCounterPayoff](MeasuredCounterPayoff.lean)、[MeasuredPayoffClose](MeasuredPayoffClose.lean) | 正规尾迭代越过测试壳并逐点固定低秩段。把坏收益排除句送入末模型，识别谓词迹并传回原收益的胜策 |
| [NoCollapse](NoCollapse.lean) | 延迟一轮的应答保持内部不变量；枚举对局生成命中同一稠密族的实际小滤子；满足应答不变量的完整辅助轮；原小坍缩稠密集族在大扩张中的可数性 |
| [OldProduct](OldProduct.lean) | 原吸收返回枝实际生产共同低秩层；升高后的原全乘积泛型与原 R* 完整保持 |
| [Pending](Pending.lean) | 返回映射固定整个旧前缀条件域；返回枝上同一滤子列的前缀泛型性；8.5 吸收后继的有限条件兑现；吸收得到的实际滤子写入全乘积任务列 |
| [LarUpload](LarUpload.lean) | 在固定前缀的同一次运行中，沿返回图识别谓词与实数族，并将指定行的传递见证上传 |
| [QueryHull](QueryHull.lean) | 保持同一谓词和查询点，把坍塌源的正负查询送回真实 $L(A,\mathbb R)$ |
| [QueueStep](QueueStep.lean) | 全乘积稠密任务的出生表；从实际有限前缀启动 7.23 吸收；实际吸收帧的后继；出生任务表接入实际吸收后继 |
| [Realization](Realization.lean) | 返回嵌入控制极限及其泛型扩张的序数高度；全部出生稠密集沿原返回图得到实际命中；公平吸收调度产生直接极限上的全乘积泛型；同一极限泛型接受旧条件，旧短前缀滤子留在测试模型 |
| [Return](Return.lean) | 同一原对局把稠密名字要求传到泛型共尾条件；分支中同一积力迫及函数名字的实际证书；分支小扩张中的实际命中与大泛型结果；分支模型内同一小力迫的序、顶元与实际名字 |
| [ReturnOrder](ReturnOrder.lean) | 全乘积及顺序的返回像恒定；原全乘积的固定返回偏序 |
| [ReturnedFilter](ReturnedFilter.lean) | 吸收后继延长每个原已接受条件；原已接受条件在任意后来行都有返回像的加强；原前缀滤子的返回像生成同一个实际滤子 |
| [RunClock](RunClock.lean) | 有限终点队列的内部终止与公平性；真实吸收运行生产终止时钟与全部编号的实际命中 |
| [Target](Target.lean) | 吸收阶段的实际集合帧及原公式；阶段记录上的实际稠密任务；保留原 G 的任意有限前缀帧；原吸收行的背景模型与全乘积数据 |
| [TestRun](TestRun.lean) | 原泛型有限启动段的实际不变量；原泛型上的实际零轮机器；原 G 内的实际任务选择及游标推进；原 G 下有限机器的真实后继 |
| [Trace](Trace.lean) | 7.23 专用博弈的有限合法历史；7.23 专用合法树的实际集合构造；专用合法树进入大坍缩扩张；专用博弈的合法追加与无终端性 |
