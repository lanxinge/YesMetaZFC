# YesMetaZFC.SetTheory.Ideal — `PREP` 第一阶段形式化总览

本目录在仅预设纯对象语言 `ZF` / `ZFDC` / `ZFC`（不假设源模型外部标准、外部良基或外部可数）的前提下，完成 `Pmax` 前置节点 `PREP` 第一阶段的理想论、非平稳理想、商强迫、可数跟踪、ω-c.c. 下生成理想、`Precipitous` 理想、泛型超幂良基性及其在 ω-c.c. / Cohen 实数强迫下保持的完整形式化。

- 总入口：[Ideal.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal.lean)（24 行）
- 全目录（含总入口 `Ideal.lean` 与 13 个子模块）共 **14 个 `.lean` 文件、7,425 行**；零 `sorry`、零 `axiom`、零 `noncomputable`、零编译告警。

## 模块分层与依赖

1. **理想基础与对偶**：`Syntax.lean` → `Dual.lean`
2. **闭无界集与非平稳理想**：`Club.lean` → `ClubIntersection.lean` → `Nonstationary.lean`
3. **正理想商偏序**：`Syntax.lean` → `QuotientOrder.lean`
4. **可数初等子模型迹与固有平稳保持**：`CountableClubTrace.lean` → `ProperStationary.lean`
5. **ω-c.c. 强迫与下生成理想**：`CCCGenerated.lean` → `CCCClub.lean`
6. **Precipitous、泛型超幂与 ω-c.c. 保持**：`Precipitous.lean` → `GenericUltrapower.lean` → `CCCPrecipitous.lean`

## 文件清单与主要结果索引

| 模块 | 行数 | 主要定义与定理（全部以 `_d`/`_m`/`_l` 形式内部化） |
| :--- | :---: | :--- |
| [Syntax.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/Syntax.lean) | 364 | `Id_ideal_d`、`Id_nonprincipal_d`、`Id_complete_d`、`Id_pos_d`、`Id_normal_d`、`Id_diag_union_d`；`id_pos_carrier_exists_l`、`id_normal_total_iff_l`、`id_diagonal_union_l` |
| [Dual.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/Dual.lean) | 254 | `Id_dual_d`；`id_dual_ideal_iff_filter_l`、`id_dual_maximal_pos_l`、`id_dual_nonprincipal_l`、`id_dual_complete_l`、`id_dual_normal_l` |
| [Club.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/Club.lean) | 210 | `Oc_acc_d`、`Oc_closed_d`、`Oc_unbounded_d`、`Oc_club_d`、`Oc_stationary_d`；`oc_club_transfer_l`、`oc_self_club_l`、`oc_tail_club_l` |
| [ClubIntersection.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/ClubIntersection.lean) | 467 | `oc_fn_club_l`、`oc_inter_club_l`、`oc_diagonal_club_l`、`oc_small_inter_club_l`（ZF 下闭交与对角交） |
| [Nonstationary.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/Nonstationary.lean) | 311 | `Oc_club_filter_d`、`Ns_ideal_d`；`ns_dual_l`、`ns_pos_iff_stationary_l`、`ns_is_ideal_l`、`ns_complete_l`、`ns_diag_union_mem_l`、`ns_normal_l`（Fodor 引理）、`ns_omega_one_l` |
| [QuotientOrder.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/QuotientOrder.lean) | 400 | `id_quotient_order_l`、`Id_part_d`、`id_generic_meets_part_l`、`id_generic_decides_l`、`id_generic_normal_l`、`id_part_of_enum_l` |
| [CountableClubTrace.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/CountableClubTrace.lean) | 388 | `cc_club_above_l`、`cc_trace_club_l`（连续统下方基数上的可数闭迹构造） |
| [ProperStationary.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/ProperStationary.lean) | 712 | `oc_image_club_l`、`oc_stationary_reflect_l`、`proper_stationary_l`、`proper_ns_trace_l`、`closed_stationary_l` |
| [CCCGenerated.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/CCCGenerated.lean) | 843 | `ccc_fn_cover_l`、`Id_gen_d`、`id_gen_exists_l`、`id_gen_ideal_l`、`ccc_gen_complete_l`、`ccc_gen_predense_l`、`ccc_gen_fn_rep_l` |
| [CCCClub.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/CCCClub.lean) | 379 | `ccc_regular_cardinal_l`、`ccc_club_ground_l`、`ccc_ns_generated_l` |
| [Precipitous.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/Precipitous.lean) | 730 | `Id_part_seq_d`、`Id_part_branch_d`、`Id_precipitous_d`；`nm_dual_precipitous_l`、`measurable_dual_precipitous_l`、`id_no_branch_rank_l` |
| [PartitionSequence.lean](PartitionSequence.lean) | 149 | `id_part_seq_of_dense_l` 由实际稠密列构造逐层细化分割 |
| [GenericUltrapower.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/GenericUltrapower.lean) | 1236 | `id_generic_rel_ultra_l`、`id_named_val_descent_false_l`、`id_precipitous_rel_wf_l`、`id_precipitous_ultrapower_wf_l`、`id_precipitous_iff_ultrapower_wf_l` |
| [WeakSuccessorChoice.lean](WeakSuccessorChoice.lean) | 119 | 选取并决定地面枚举中最早的下降后继 |
| [WeakSuccessor.lean](WeakSuccessor.lean) | 244 | `il_descent_name_l`、`id_named_subset_min_l` |
| [WeakWellFounded.lean](WeakWellFounded.lean) | 133 | `il_weak_ground_power_l`、`id_weak_bounded_wf_l` |
| [WeakRank.lean](WeakRank.lean) | 212 | `il_weak_rank_l` 构造实际序数下降秩，`id_weak_precipitous_rel_wf_l` 给出有界代表关系的外部良基性 |
| [CCCPrecipitous.lean](file:///e:/Lean/YesMetaZFC/YesMetaZFC/SetTheory/Ideal/CCCPrecipitous.lean) | 835 | `ccc_preserves_precipitous_l`、`ccc_ns_precipitous_l`、`cohen_measurable_precipitous_l` |

## 局部构建方式

仅编译验证本目录入口（不运行全局构建或仓库脚本）：

```powershell
lake --wfail build YesMetaZFC.SetTheory.Ideal
```
