import YesMetaZFC.Model.SetTheory.EM.Realization
import YesMetaZFC.Model.SetTheory.EM.FiniteQuotient
import YesMetaZFC.Model.SetTheory.EM.FiniteMap
import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.Model.SetTheory.EM.OrdinalRealization
import YesMetaZFC.Model.SetTheory.EM.ClubComparison
import YesMetaZFC.Model.SetTheory.EM.TermSupport
import YesMetaZFC.Model.SetTheory.EM.BlueprintTailSupport
import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalHeight
import YesMetaZFC.Model.SetTheory.EM.CollapseRelativeLayer
import YesMetaZFC.Model.SetTheory.EM.BlueprintImage

/-! # 有真实实现的弱 Skolem 项模型

内部公式项的集合商，以及外部有限嵌套项的关系式取值、最小闭包与良基性；
同一实际测度一集合对全部内部公式、有限元数和小基集参数同时不可分辨。
实际源公式蓝图直接定义商，并与每个已实现序数初段的精确标准项像识别。
实际项商的每个值有真实的内部有限序数支撑。正规测度给出相隔的同值有限尾列。
原蓝图标准项的值若低于极限指标处的不可分辨元，则有严格较早支撑的同值标准项代表。
实际内部项商也满足同一支撑下降，同值换元覆盖模型内的任意有限元数。
短长度实际项商的序数值域坍塌到指定正则序数，不可分辨元的坍塌枚举连续且值域为 club。
相对构造层中的存在见证按最小序数码读取，使字面蓝图标准项商初等地取值。
当实际 ω 的成员均有标准数码时，反编译给出全内部项值的标准代表；短项商的传递坍塌覆盖整个相对层。
同一正则不可数序数内的连续递增枚举给出两个 club，供同一源结构中的蓝图逐码比较。
-/
