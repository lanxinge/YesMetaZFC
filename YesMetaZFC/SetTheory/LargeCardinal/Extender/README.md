# 扩展器与有限支撑超幂

[Overview](Overview.lean) 汇集短扩展器、支撑、超幂与移位的主要接口。需要逐项核对前提时，从下列专题进入。

| 资料 | 阅读入口 |
| --- | --- |
| 有限支撑测度和原关系超幂 | 下方文件表列出本层模块。真实 Woodin 嵌入导出的扩展器见 [DerivedLimit](DerivedLimit.lean)。 |
| 临界点测度与种子 | [Seed](Seed/README.md) 处理单种子族的构造、可数共同赋值和从迹读回测度。 |
| 正次数的商和移位 | [Sigma](Sigma/README.md) 处理理论表、投射截点、因子与移位。 |
| 迭代中的用途 | [Degree](../Iteration/Degree/README.md) 讨论给定区间的次数保持、移位和直极限。 |

## 本层模块

### 超幂与基本构造

| 模块 | 数学内容 |
| --- | --- |
| [BoundedDescent](BoundedDescent.lean) | 有界代表上的良基性不需要幂集公理 |
| [BoundedGraph](BoundedGraph.lean) | 有界共同支撑关系就是原极限关系的逆像；有界代表关系的源内图与原极限投影 |
| [BoundedIdentity](BoundedIdentity.lean) | 原有界池中恒等代表的实际值 |
| [BoundedRaw](BoundedRaw.lean) | 共同有界代表池到未坍塌商的满呈示 |
| [BoundedRealization](BoundedRealization.lean) | 所属源的有界坍塌直接识别原始商的低层 |
| [BoundedRepresentative](BoundedRepresentative.lean) | 实际超幂中有限幂子集的同支撑有界代表 |
| [BoundedTransport](BoundedTransport.lean) | 源内有界代表及其求值图的传输 |
| [BoundedValue](BoundedValue.lean) | 所属源的求值图辨认施加超幂的实际常值像 |
| [CopyApplication](CopyApplication.lean) | 代表复制与有限坐标拉回交换；双映射复制的带支撑代表方程；双映射复制整个有限支撑超幂；同时施加两侧扩展器并自动复制 |
| [CopyBounded](CopyBounded.lean) | 复制图在临界点像以下等于所属嵌入 |
| [CopySeed](CopySeed.lean) | 双映射复制保持实际坐标类 |
| [CopySubsets](CopySubsets.lean) | 实际支撑迹沿所属源嵌入传输；复制图与所属嵌入在全部有限支撑幂子集上一致 |
| [CopySuccessor](CopySuccessor.lean) | 复制的序数限制在目标内还原为完整小域限制；可数源的完整超幂在包含源中的实际呈示；从有限幂子集的一致性恢复整个小传递集合上的映射；同一复制图在传递后继上的支撑保持 |
| [Overview](Overview.lean) | 扩展器理论的公共入口 |
| [SetCode](SetCode.lean) | 用有限 κ 幂的子集编码 κ 值代表；两段有限坐标的实际分块投影；集合值代表的共同编码 |
| [SetCopy](SetCopy.lean) | 给定集合复制因子的支撑及全部子集交换；给定原商极限到工作集合像的复制因子；沿大模型超幂复制到 j(A) |
| [SetInclusion](SetInclusion.lean) | 有限转置矩阵的超幂值；拥有集合的超幂像中的完整内部真值；拥有集合之像中的完整分量嵌入；小源超幂到拥有集合之像的完整初等嵌入 |
| [SourceJointFiber](SourceJointFiber.lean) | 可数约束层的有界读取；相对测度的源内共同约束层；所属模型的共同纤维实现施加源中的全部可数约束 |
| [SourceLimit](SourceLimit.lean) | 源内下降代表列的实际测度约束族；共同纤维把下降代表列变成实际下降值列；超幂外部下降链的源内回收；所属模型内部短扩展器的实际施加良基性 |
| [SourceNode](SourceNode.lean) | 标签关系下降链的统一源内代表界；内部所属扩展器保持实际后继的枝反射；内部所属扩展器的完整实际后继节点 |
| [SourceSubsets](SourceSubsets.lean) | 所属模型自身超幂的有界子集回收 |
| [SourceSuccessors](SourceSuccessors.lean) | 同一内部扩展器的两侧后继及向原所属模型的编码搬运 |
| [SourceTrace](SourceTrace.lean) | 源拥有扩展器时的支撑迹 |
| [Strength](Strength.lean) | 在既有分量上扩张谓词；同一个有限支撑极限的完整谓词初等性；不可达支撑长度处的真实强度上界；指定秩层的覆盖与原谓词一致性恢复 |
| [StrengthAgreement](StrengthAgreement.lean) | 从序数子集覆盖得到支撑以下的有限幂一致性 |
| [StrengthRank](StrengthRank.lean) | 最大强度的实际有界证书及外层回拉；所属源的最大强度在严格秩截断中保持 |
| [Truncation](Truncation.lean) | 派生有限支撑测度的正规性；扩展器的标准坐标与临界点；有限列表示中的前缀投影与末项唯一性；有界投影的实际图条件 |
| [UltraCertificate](UltraCertificate.lean) | 常值像以下的处处有界代表；任意超幂下降链的统一源内值域界；从原代数证书恢复完整超幂边 |
| [UltraSupport](UltraSupport.lean) | 支撑端点由实际临界点像界住；指定实际超幂的支撑界 |
| [Ultrapower](Ultrapower.lean) | 全分量图的代表读取及恒等、复合律；全部源分量的带标号并及其实际过渡关系；全部有限支撑分量及映射的集合装配；有限支撑测度族的完整定向系统 |
| [Value](Value.lean) | 关系实现中的实际代表与完整公式 |
| [ValueApply](ValueApply.lean) | 同一实际超幂中的求值等式 j(f)(a)=[a,f] |
| [ValueBound](ValueBound.lean) | 同一代表的有界真值在两次施加之间一致；后继中的有限幂子集具有处处有界的源内代表 |
| [WellFounded](WellFounded.lean) | 极限边的共同有限支撑约束；极限下降链及其点态约束的原公式；共同纤维证明整个有限支撑极限良基 |

### 原关系与源内表示

| 模块 | 数学内容 |
| --- | --- |
| [OwnerAxioms](OwnerAxioms.lean) | 传递供体中的相对短扩张子公理 |
| [RawAgreementRead](RawAgreementRead.lean) | 实际隶属源中的原关系支撑数据；实际隶属呈示中的共同图与有限幂一致性 |
| [RawAlphabet](RawAlphabet.lean) | 原生单步的完整输出；原生一步施加的字母满像与有限前缀 |
| [RawApplication](RawApplication.lean) | 原对象码极限中的函数应用等式 |
| [RawCoherence](RawCoherence.lean) | 严格秩段中的全内部分离与小定义域收集；相对秩段及初等回拉的完整源证书；读取超幂证书所需的有限闭性；原关系后继的有限读写闭性 |
| [RawColimit](RawColimit.lean) | 原对象码后继的未坍塌极限 |
| [RawConstant](RawConstant.lean) | 对象码极限中同支撑的原子方程；任意支撑的常值代表在原关系极限中一致 |
| [RawCopy](RawCopy.lean) | 两张原关系图之间的实际测度对应；两端实际原关系分量之间的完整初等复制 |
| [RawCopyClass](RawCopyClass.lean) | 原关系共同切片上的实际下一分量与完整 Łoś；原关系中的有限幂对象；原关系有限幂的实际子集一致性；对象码分量的规范定义 |
| [RawCopyEvaluation](RawCopyEvaluation.lean) | 有界池求值沿原关系复制的保持 |
| [RawCopyMaps](RawCopyMaps.lean) | 原关系复制在有限幂子集上的交换条件 |
| [RawCopyPull](RawCopyPull.lean) | 原所属图上有限支撑的实际像；原关系支撑投影的实际复制；实际重排下原代表复制与投影交换 |
| [RawCopySyntax](RawCopySyntax.lean) | 原关系复制的统一节点公式 |
| [RawCountable](RawCountable.lean) | 原关系超幂代表的有限对象码；可数原关系模型的实际扩展器极限仍可数 |
| [RawEvaluation](RawEvaluation.lean) | 对象码极限中新成员的完整有界覆盖；原函数在对象码极限中的实际求值；原池节点在对象码极限中的求值公式 |
| [RawEvaluationRead](RawEvaluationRead.lean) | 工作模型中原池求值的实际代表 |
| [RawExactHistory](RawExactHistory.lean) | 所属模型中的最大强度证书；原关系后继中的最大子集覆盖；较高共同层保持原子集的全局实现与缺失 |
| [RawGraphSyntax](RawGraphSyntax.lean) | 对象码定义域上的原扩展器重排；原对象码投影的恒等与复合律；对象码分量间的实际统一过渡；原关系全部分量的统一过渡图与标签集合 |
| [RawMembershipSystem](RawMembershipSystem.lean) | 原关系坐标图与实际隶属源的同一投影；给定原关系系统在真实隶属源上的完整读取；实际隶属商系统的原关系实例 |
| [RawOwnedCopy](RawOwnedCopy.lean) | 有界节点在指定实际超幂中的求值；有界节点中的常值代表；有界超幂的实际像在所属源中计算；有界超幂池的精确有界编码 |
| [RawPowerStep](RawPowerStep.lean) | 实际扩展器分量的幂集计数；实际扩展器直接极限的幂集计数保持；同一次原生施加保持幂集计数不变量 |
| [RawPresent](RawPresent.lean) | 原共同支撑约束的函数复合形式；实际支撑边的原函数解释；原模型有限支撑的反向读取；原有界池约束与对象码极限关系 |
| [RawProjection](RawProjection.lean) | 共同低层内实际有限支撑的原关系过渡 |
| [RawQualityCopy](RawQualityCopy.lean) | 原所属模型中的 nice 扩展器在工作源中的实际像 |
| [RawRank](RawRank.lean) | 全部原关系支撑分量的规范结构码；同一原关系源的全部有限支撑与初等定向极限；全部原关系支撑的实际初等极限；原关系定向极限的完整有界代表覆盖 |
| [RawRankSource](RawRankSource.lean) | 短扩展器、不可达支撑与最大强度的单一有界公式；原一步证书内的共同秩段与有界池；原共同秩段构造的有限全称规则；原一步证书生成两侧共同秩段及递归闭包 |
| [RawSetCopy](RawSetCopy.lean) | 原关系商类复制保持实际系统箭头；两个原关系有限支撑极限之间的完整复制；工作模型中原关系坐标的实际支撑值；原有界池的完整实现与复制交换 |
| [RawStrength](RawStrength.lean) | 原最大强度证书与支撑以下的双向子集读取 |
| [SeedCollapse](SeedCollapse.lean) | 源内坐标代表与坐标原子；扩展器支撑在同一商极限中的坐标像；正规性使坐标像对前驱封闭；原始关系超幂中的完整支撑初段 |
| [SingletonSeed](SingletonSeed.lean) | 长度一的扩张子支撑 |
| [SkolemSource](SkolemSource.lean) | 实际源中的有限程序与有限赋值空间；源内实际存在的有限真值表；有限代表列的源内转置矩阵；Skolem 见证的源内有限证书 |
| [SkolemStep](SkolemStep.lean) | 小壳闭包在严格相对秩段中的保持；小 Skolem 壳的源内塌缩及跨源隶属；指定秩层种子的小壳调整 |
| [SuccessorApplication](SuccessorApplication.lean) | 有界集合代表在固定支撑上的迹一致；同一扩展器的两次施加保持支撑以下的子集一致性；后继一致性的自动构造入口 |
| [SystemRead](SystemRead.lean) | 从传递工作源读取原超幂分量；原有限支撑超幂系统的一阶证书；有限支撑代表与过渡方程的绝对性；从传递工作源读取整个指定超幂系统 |
| [TestAgreement](TestAgreement.lean) | 行号压缩与有限幂测试域变化的等价性 |
| [Trace](Trace.lean) | 有限支撑代表的函数空间与拉回方程；有界代表与共同支撑关系的有界原公式；背景编码与原模型自然数分离的源；有限支撑系统的实际源数据 |
| [TupleValue](TupleValue.lean) | 有限坐标列的实际坍塌值 |
| [WordIndex](WordIndex.lean) | 有限幂子集包含传递整张有限列编号 |
| [WordSequence](WordSequence.lean) | 把有限列及测试的整列从一个施加源送到另一个 |

### 支撑与生成元

| 模块 | 数学内容 |
| --- | --- |
| [GeneratedClosure](GeneratedClosure.lean) | 有限支撑生成部分的 rudimentary 闭性 |
| [GeneratedEdge](GeneratedEdge.lean) | 所属模型短扩张子的生成表示与测度迹 |
| [GeneratedFork](GeneratedFork.lean) | 两条分叉边从同一末端图导出的测试 |
| [GeneratedFragment](GeneratedFragment.lean) | 导出扩张子的有界片段 |
| [GeneratedHull](GeneratedHull.lean) | 给定序数界以下的有限支撑壳 |
| [GeneratedMeasure](GeneratedMeasure.lean) | 从实际超幂读回原测度 |
| [GeneratedNames](GeneratedNames.lean) | 临界点后继层中的名字 |
| [GeneratedPull](GeneratedPull.lean) | 从较小支撑到共同支撑 |
| [GeneratedReduction](GeneratedReduction.lean) | 去掉生成元上界以外的坐标 |
| [GeneratedRigidity](GeneratedRigidity.lean) | 有限支撑生成部分上两张因子图的一致性 |
| [GeneratedSource](GeneratedSource.lean) | 有限支撑求值需要的源模型闭性 |
| [GeneratedSpace](GeneratedSpace.lean) | 有限支撑求值所在的函数空间 |
| [GeneratedSupport](GeneratedSupport.lean) | 有限序数支撑的共同细化 |
| [GeneratedUltrapower](GeneratedUltrapower.lean) | 实际超幂的有限支撑表示 |
| [GeneratorCardinal](GeneratorCardinal.lean) | 生成元无界时的内部基数性 |
| [GeneratorClosure](GeneratorClosure.lean) | 含临界点后继的自然长度与截点 |
| [GeneratorGap](GeneratorGap.lean) | 临界点之上一段序数的单坐标表示 |
| [GeneratorSupport](GeneratorSupport.lean) | 超幂的最小序数支撑和复合图的分解 |
| [SupportChoice](SupportChoice.lean) | 有界存在式在共同支撑上的选值 |
| [SupportCollapse](SupportCollapse.lean) | 有限支撑商的坍塌与原子真值 |
| [SupportCompletion](SupportCompletion.lean) | 短商的平凡补全与生成元上界 |
| [SupportConstant](SupportConstant.lean) | 常值名字与对角图 |
| [SupportCountable](SupportCountable.lean) | 外部可数条件与支撑商良基性 |
| [SupportCylinder](SupportCylinder.lean) | 与旧测度分量逐项核对 |
| [SupportDecision](SupportDecision.lean) | 有界公式在支撑滤子中的二择性 |
| [SupportDiagram](SupportDiagram.lean) | 直极限代表与有限支撑名字 |
| [SupportDifference](SupportDifference.lean) | 商前名字的外延性 |
| [SupportEmbedding](SupportEmbedding.lean) | 零次商的共尾嵌入 |
| [SupportExistence](SupportExistence.lean) | 有界存在量词的逐点判据 |
| [SupportExtension](SupportExtension.lean) | 低层作用的延伸与测度迹 |
| [SupportFactor](SupportFactor.lean) | 截取支撑所得的共尾因子图 |
| [SupportFilter](SupportFilter.lean) | 由有限支撑分量得到柱集滤子 |
| [SupportFixed](SupportFixed.lean) | 局部生成元上界与因子图的固定段 |
| [SupportGeneration](SupportGeneration.lean) | 由原始商恢复生成壳及全部测度测试 |
| [SupportGenerators](SupportGenerators.lean) | 截短支撑保持生成元和自然长度 |
| [SupportInclusion](SupportInclusion.lean) | 只扩大支撑长度的移位 |
| [SupportInterpretation](SupportInterpretation.lean) | 低层名字在导出嵌入中的解释 |
| [SupportLevels](SupportLevels.lean) | 相对测度上的共同约束层 |
| [SupportLos](SupportLos.lean) | 有限支撑零次商的有界 Łoś 定理 |
| [SupportLowCollapse](SupportLowCollapse.lean) | 低层原始关系的实际良基坍塌 |
| [SupportNames](SupportNames.lean) | 坍塌前的有限支撑名字和两种原子关系 |
| [SupportQuotient](SupportQuotient.lean) | 有限支撑直极限是名字关系的满射商 |
| [SupportRecovery](SupportRecovery.lean) | 从生成表示还原零次商及其原图 |
| [SupportReduction](SupportReduction.lean) | 低层名字的前驱仍有低层代表 |
| [SupportRefinement](SupportRefinement.lean) | 将有限个名字同时改写到一个支撑 |
| [SupportRestriction](SupportRestriction.lean) | 全商坍塌图在低层的限制 |
| [SupportSeed](SupportSeed.lean) | 支撑本身就是恒等名字的值 |
| [SupportTests](SupportTests.lean) | 由外部可数支撑条件选出测试列 |
| [SupportValuation](SupportValuation.lean) | 完整赋值上的有界见证 |
| [SupportWellFounded](SupportWellFounded.lean) | 同时实现相邻边的测试排除支撑商下降列 |

### 片段与临界点

| 模块 | 数学内容 |
| --- | --- |
| [FragmentDecoding](FragmentDecoding.lean) | 一份片段同时读出所有低序数的成员真值 |
| [FragmentDiagonal](FragmentDiagonal.lean) | 片段解码的对角集 |
| [FragmentOccurrence](FragmentOccurrence.lean) | 扩张子片段的出现高度 |
| [FragmentOmission](FragmentOmission.lean) | 完整低层片段遗漏一个旧子集 |
| [IndexedClosure](IndexedClosure.lean) | 跨源短扩展器的定长列闭性 |
| [IndexedCritical](IndexedCritical.lean) | 连续统闭性给实际活动边的临界点下界 |

### 名字与求值

| 模块 | 数学内容 |
| --- | --- |
| [NameComparison](NameComparison.lean) | 两个名字在共同支撑上的原子真值集 |
| [NameDomain](NameDomain.lean) | 压低后的名字域 |
| [NameEvaluation](NameEvaluation.lean) | 用低片段判定名字落入给定集合的像 |
| [NamePredicate](NamePredicate.lean) | 只在低层上量化的名字与测试 |
| [NameTruth](NameTruth.lean) | 相等、隶属的低片段判据 |

### 可数实现与导出映射

| 模块 | 数学内容 |
| --- | --- |
| [Countable](Countable.lean) | 可数源与可数支撑的实际超幂可数 |
| [CountablePositions](CountablePositions.lean) | 可数批支撑共用一张位置表 |
| [DerivedAgreement](DerivedAgreement.lean) | 共同测度测试决定两个图在低层的值 |
| [DerivedCoherence](DerivedCoherence.lean) | 长测度族对任意内部有限重排的协调性 |
| [DerivedFactor](DerivedFactor.lean) | 导出测度在因子图下逐个支撑吻合 |
| [DerivedFamily](DerivedFamily.lean) | 从共同低层上的图导出长测度族 |
| [DerivedLimit](DerivedLimit.lean) | 武丁派生扩展器的完整极限与原目标比较 |
| [DerivedNormal](DerivedNormal.lean) | 低段导出测度的源内正规性 |
| [DerivedSingleton](DerivedSingleton.lean) | 由同一张低枚举取得单点名字 |

### 下降与移位

| 模块 | 数学内容 |
| --- | --- |
| [DescentHeight](DescentHeight.lean) | 含有扩张子图的源上下降列强制层号可数共尾 |
| [Shift](Shift.lean) | 零次移位定理 |
| [ShiftCollapse](ShiftCollapse.lean) | 零次移位在传递坍塌上的有界初等性 |
| [ShiftCoordinates](ShiftCoordinates.lean) | 用供体图逐点移动支撑 |
| [ShiftDiagonal](ShiftDiagonal.lean) | 常值图和移位图组成的交换方块 |
| [ShiftLevel](ShiftLevel.lean) | 带被动序列的零次移位 |
| [ShiftMeasures](ShiftMeasures.lean) | 移位所需的正测试 |
| [ShiftNames](ShiftNames.lean) | 零次移位的代表函数与支撑 |
| [ShiftRefinement](ShiftRefinement.lean) | 移位和支撑细化可交换 |
| [ShiftRelation](ShiftRelation.lean) | 原始关系之间的零次移位图 |
| [ShiftRigidity](ShiftRigidity.lean) | 由支撑确定实际边的唯一移位 |
| [ShiftSeed](ShiftSeed.lean) | 移位图在全部有限支撑上的值 |
| [ShiftTable](ShiftTable.lean) | 一个支撑上的整张真值表 |
| [ShiftTrace](ShiftTrace.lean) | 由实际方块恢复支撑图与正测试 |
| [ShiftTruth](ShiftTruth.lean) | 零次移位保持逐点有界真值 |

### 弱背景

| 模块 | 数学内容 |
| --- | --- |
| [WeakAgreement](WeakAgreement.lean) | 共用后继层时零次商不增加临界点子集 |
| [WeakReturn](WeakReturn.lean) | 用供体的测度图读回低关系 |
| [WeakSubsets](WeakSubsets.lean) | 弱可顺从性与任意高值的有界枚举 |
| [WeakTrace](WeakTrace.lean) | 支撑处逐位读取代表的成员纤维 |

### 其他比较与边界

| 模块 | 数学内容 |
| --- | --- |
| [Branch](Branch.lean) | 共同纤维保持超幂后继的枝反射 |
| [CollapseAgreement](CollapseAgreement.lean) | 活动边共同层的同时坍塌 |
| [CommonGenerators](CommonGenerators.lean) | 共同低层上的生成元不变性 |
| [CommonImage](CommonImage.lean) | 共同极限秩段中的原超幂像 |
| [Coordinates](Coordinates.lean) | 原嵌入对实际源分量的因子图；原求值与有限坐标过渡交换；全部有限支撑求值的装配与极限因子；每个支撑序数都有真实的坐标代表 |
| [CriticalModels](CriticalModels.lean) | 临界点层与其像的模型公理 |
| [CriticalPoint](CriticalPoint.lean) | 原内部短扩展器的实际临界点 |
| [EmbeddingCountable](EmbeddingCountable.lean) | 源中实际存在的完整初等嵌入尝试树；源内可数域上的完整初等嵌入回收 |
| [FixedTests](FixedTests.lean) | 固定字母表上的有限幂测试 |
| [FunctionMap](FunctionMap.lean) | 两张图在 κ 值代表函数上相同 |
| [FunctionValue](FunctionValue.lean) | 原始商中任意有限组对象的共同支撑代表；未坍塌商中函数求值的源内代表 |
| [LastTestLevel](LastTestLevel.lean) | 有限幂测试一致的最大初段 |
| [Length](Length.lean) | 坍塌后因子及原嵌入的交换三角；坍塌因子固定长度，超幂恢复原临界点 |
| [LevelTransfer](LevelTransfer.lean) | 把测度像的外部共同纤维回收到所属源；节点内部的共同纤维条件及实际源内见证；同一极限秩源中的短扩展器向所属模型提升；原短扩展器在初始秩模型中的所属判断 |
| [LevelWellFounded](LevelWellFounded.lean) | 极限 Jensen 层上的内部扩张子良基性 |
| [Limit](Limit.lean) | 武丁测度族的实际良基定向极限 |
| [LocalFormula](LocalFormula.lean) | 所属短扩展器与不可达性的外层公式 |
| [LocalRead](LocalRead.lean) | 所属模型内部测度族的实际相对解释 |
| [MeasureLength](MeasureLength.lean) | 从测度图读回支撑长度 |
| [NormalSource](NormalSource.lean) | 正规性在子集一致的源之间传递 |
| [NormalSyntax](NormalSyntax.lean) | 扩展器正规性的坐标图 |
| [OmegaClosed](OmegaClosed.lean) | 可数支撑列属于所属源的严格秩段；有界可数闭所属模型实现背景中的全部可数测度约束；有界可数闭所属模型的跨模型施加良基性；指定跨源超幂与所属模型的共同强度秩段 |
| [ParallelEdges](ParallelEdges.lean) | 同一扩张子在两个源上的低层一致性 |
| [PowerDiagonal](PowerDiagonal.lean) | 有限幂上的层内对角论证 |
| [PrincipalPower](PrincipalPower.lean) | 从主测度收回各有限幂的相对幂集 |
| [Product](Product.lean) | 从测度族构造扩展器算子；扩展器算子的布尔运算和坐标变换；扩展器保持有限坐标上的乘积 |
| [RankAgreement](RankAgreement.lean) | 内部正则秩段的超幂就是原超幂的严格秩段；同源同扩展器的实际超幂唯一；共同正则秩段上的超幂一致性 |
| [RankLift](RankLift.lean) | 原所属短扩展器公式在严格极限秩段中的保持；严格极限秩段中的短扩展器向上保持 |
| [ReflectHull](ReflectHull.lean) | 有限反射层的实际可数壳 |
| [Represent](Represent.lean) | 任意有限种子的源函数求值都进入现有极限 |
| [RestrictedEdge](RestrictedEdge.lean) | 实际超幂在共同低层上的限制 |
| [TreeBranch](TreeBranch.lean) | 相对于源模型的有限支撑测度族；全部有限支撑源分量的统一模型图；全系统过渡映射的统一图公式；有限幂一致性搬运小关系及其传递塌缩 |
