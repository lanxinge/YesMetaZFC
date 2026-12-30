import YesMetaZFC.SetTheory.Ideal.Syntax
import YesMetaZFC.SetTheory.Ideal.Dual
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Ideal.ClubElementary
import YesMetaZFC.SetTheory.Ideal.ClubCardinals
import YesMetaZFC.SetTheory.Ideal.ClubAgreement
import YesMetaZFC.SetTheory.Ideal.ClubNondecreasing
import YesMetaZFC.SetTheory.Ideal.ClubRowUnion
import YesMetaZFC.SetTheory.Ideal.ClubRowCofinality
import YesMetaZFC.SetTheory.Ideal.ClubPreimage
import YesMetaZFC.SetTheory.Ideal.ClubSquareFamily
import YesMetaZFC.SetTheory.Ideal.ShiftMinimum
import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.SetTheory.Ideal.StationaryWitness
import YesMetaZFC.SetTheory.Ideal.StationaryIntersection
import YesMetaZFC.SetTheory.Ideal.StationaryDerived
import YesMetaZFC.SetTheory.Ideal.StationaryPartition
import YesMetaZFC.SetTheory.Ideal.QuotientOrder
import YesMetaZFC.SetTheory.Ideal.CountableClubTrace
import YesMetaZFC.SetTheory.Ideal.ProperStationary
import YesMetaZFC.SetTheory.Ideal.CCCGenerated
import YesMetaZFC.SetTheory.Ideal.CCCClub
import YesMetaZFC.SetTheory.Ideal.Precipitous
import YesMetaZFC.SetTheory.Ideal.GenericUltrapower
import YesMetaZFC.SetTheory.Ideal.WeakRank
import YesMetaZFC.SetTheory.Ideal.CCCPrecipitous

/-! # 理想论、非平稳理想、商强迫与 ω-c.c. Precipitous 保持

本目录统一组织 `PREP` 阶段第一阶段的正式 Lean4 形式化内容：
- 理想、滤子、对偶、正规性与 σ/κ-完备性（`Syntax`, `Dual`）；
- 闭无界集与对角交/小交、正则不可数基数上的非平稳理想 `NS_κ`（`Club`, `ClubIntersection`, `Nonstationary`）；
- 正理想商偏序 `P(D)/J` 与泛型基本性质（`QuotientOrder`）；
- 可数全等/固有强迫与连续统下方 `ω₁` 上的闭无界集及平稳集反射（`CountableClubTrace`, `ProperStationary`）；
- ω-c.c. 强迫下由旧理想生成的新理想、`NS_κ` 的地模型闭集跟踪与保持（`CCCGenerated`, `CCCClub`）；
- 分割序列树、无分支秩映射、可测基数对偶、泛型超幂良基性及其在 ω-c.c. 与 Cohen 实数强迫下的保持（`Precipitous`, `GenericUltrapower`, `CCCPrecipitous`）。
-/
