# 证明边界、可信依赖与全源构建核验

本文档阐明项目中 **“Lean 元层证明”、“一阶对象理论推导”与“模型内部相对化语义”** 三者之间的精确边界，并说明全源构建与持续集成（CI）的核验标准。

- 具体形式化定理与数学前提速查见 [TROPHIES.md](TROPHIES.md)；
- 公共证明接口与自动化策略见 [ENGINEERING.md](ENGINEERING.md)。

---

## 1. 全源构建与核验命令

```bash
# 1. 构建默认公共入口（任何 warning 均会导致构建失败）
lake --wfail build

# 2. 编译主包全部 Lean 源文件，含默认入口没有导入的模块
python scripts/lean_cache.py build

# 3. 完整原生构建（CI 标准门禁）：在全源构建基础上，同时编译全部原生对象、静态库与共享库
python scripts/lean_cache.py build --native
```

[构建脚本的 `sources` 函数](../scripts/lean_cache.py) 枚举根文件 `YesMetaZFC.lean` 和 `YesMetaZFC/` 下全部 `.lean` 文件。默认入口只沿导入关系构建。另行构建的项目包括 [MathlibBridge](../MathlibBridge/README.md)、[HerbrandCollection](RESTORE.md#独立工程) 和 [LeanBatch](RESTORE.md#导入复用)。
构建结果只对应运行时的源码和所选目标。定理的前提和结论以实际声明为准。

---

## 当前 Lean 公理边界

阅读与调用本项目中的定理时，请严格区分以下三个语义层次：

| 层次 | 数学含义与表现形式 |
| --- | --- |
| **1. Lean 元层（Host Metatheory）** | Lean 4 宿主环境中的类型、证明项及其对内核基础公理（`propext`、`Quot.sound`、`Classical.choice`）的依赖。 |
| **2. 一阶对象理论层（Object Theory）** | 对象语言中的 $\mathrm{Q}$、$\mathrm{PA}$、$\mathrm{Z}_2$、$\mathrm{KP}$、$\mathrm{KPi}$、$\mathrm{ZF}$、$\mathrm{ZFC}$ 等形式公理系统；定理受显式的模型满足前提（`M.Models Γ`）或一阶语法推导（`Derives Γ φ`）约束。 |
| **3. 模型内部相对层（Internal / Relative Models）** | 固定背景模型 $\mathcal{M}$ 内部通过公式或集合编码构造的相对结构及其满足关系，如可构造宇宙 $L$、规范内模型 $L(\mathbb{R})$、$\mathrm{HOD}$、力迫泛型商 $\mathcal{M}[U]$ 以及模型内部的集合结构码 $(X, R)$。 |

### 1.1 元层经典推理与对象理论选择公理的区分
- **宿主经典推理与对象选择公理。** 宿主层在 `Prop` 中用排中律，可能使 `#print axioms` 列出 `Classical.choice`。对象模型是否需要选择，须查看理论、局部选择证书及定理的其他输入。例如 [`unique_maximum_l`](../YesMetaZFC/Model/Forcing/Maximum/Unique.lean) 使用 ZF 和各非零条件上的唯一性，而 [`maximum_l`](../YesMetaZFC/Model/Forcing/Maximum/Bounded.lean) 使用 ZFC。
- **宿主 `Prop` 存在性 $\neq$ 宿主 `Type` 数据选择**：反过来，证明了宿主命题 `∃ x, P x` 也不自动成为 `Type` 层可引用的函数或模型载体数据。本库严格控制 `noncomputable` 的使用：在通用模型底座、算术子库等模块中，配对、商与同构逆均通过显式关系图或携带逆映射的数据结构实现，不借用 `Classical.choose` 构造全局不可计算的模型载体。

### 1.2 公理与证明缺口的核对
- 生产证明不引入自定义 `axiom`。开发中的缺口用显式 `sorry` 标记。`--wfail` 会把所构建目标的警告视为失败，默认入口和主包全源的覆盖范围见第 1 节。
- 用 `#print axioms <定理名>` 和类型签名核对具体声明。比如 [Zermelo 入口](../YesMetaZFC/Model/Zermelo.lean) 分别检查 `model`、`rules`、`models_z` 和 `z_consistent` 的零公理依赖。复用原 ZF 检查器的结果另看 [CheckedLift](../YesMetaZFC/Model/Zermelo/CheckedLift.lean) 的逐项输出。

---

## 2. 句法推导（`Derives`）、模型满足（`Models`）与非标准模型

1. **`Derives` 与 `Models` 的边界**：
   - `Derives Γ C φ` 是一阶 Hilbert 推导核中的纯句法推导结论；
   - `M.Models Γ` 是结构 `M` 在指定语义下满足理论 `Γ` 的模型论结论。
   - 模型语义定理不会自动转化成指定算术编码下的对象内部证明树；从相对模型性导出外部模型性，或从模型真值经完备性导出 `Derives`，都必须调用显式形式化的传输或完备性定理。
2. **外部非良基与非标准内部 $\omega$**：
   - 任意满足 $\mathrm{KP}$ / $\mathrm{ZF}$ / $\mathrm{ZFC}$ 的一阶模型 $\mathcal{M}$，其内部自然数集 $\omega^{\mathcal{M}}$ 不假定与宿主 `Nat` 同构，其隶属关系 $\in^{\mathcal{M}}$ 也不假定在宿主层良基。
   - [KP](../YesMetaZFC/SetTheory/Axioms/KP.lean) 的分离和收集模式只直接接受 $\Delta_0$ 公式。若要通过分离构造反例集再归纳，需要相应的分离证书。[KPi](../YesMetaZFC/SetTheory/Axioms/KPInduction.lean) 另给出适用于任意对象公式的成员归纳模式。两种方法都须核对公式及模型参数，不能把任意宿主谓词直接当作对象公式。
3. **局部测试壳与完整 ZF 模型的区分**：
   - 对有限公式反射层、可数初等子结构 $N\prec H(\chi)$、其传递坍塌及吸收测试壳，分别使用已取得的反射、传递性、分离或统一化证书。一般的初等子结构还需经过[坍塌](../YesMetaZFC/SetTheory/Collapse/README.md)才能取得传递副本。若后续需要完整 ZF，须另有该载体的模型性证明。

---

## 3. 各领域核心接口与边界导航

| 研究领域 | 导航文档与源码入口 | 核心边界提醒 |
| --- | --- | --- |
| **一阶语法、推导与通用模型语义** | [YesMetaZFC/Logic.lean](../YesMetaZFC/Logic.lean)、[Model/README.md](../YesMetaZFC/Model/README.md) | 统一使用普通 `Derives` 推导核与显式结构满足关系；相对模型性不自动反射为外部模型性。 |
| **自然数证明证书与 AST 自指编码** | [NAT_DECODING.md](NAT_DECODING.md) | 保留全部 11 种公式构造子的 `IntrinsicQuotation`；纯公式自身编码由 `PureQuotation` 独立提供。 |
| **定义消元与 110 个支撑符号规格** | [ELIMINATION.md](ELIMINATION.md) | 119 条有限公理基与原支撑理论推导等价；闭句与开放公式均可双向传回纯隶属语言 ZFC。 |
| **ZFC 元数学、一致性与独立性定理** | [TROPHIES.md](TROPHIES.md) | Rosser、Löb、哥德尔第二不完备、带参数不动点、Tarski 真不可定义性及 CH 独立性的精确前提。 |
| **模型内部满足关系、超幂与反射** | [Model/SetTheory/Internal/README.md](../YesMetaZFC/Model/SetTheory/Internal/README.md) | 内部公式码允许非标准长度；源模型内部关系与背景隶属关系严格区分。 |
| **内模型 $J/L$、$L(\mathbb{R})$ 与 $\mathrm{OD}/\mathrm{HOD}$** | [InnerModel/README.md](../YesMetaZFC/SetTheory/InnerModel/README.md) | 明确区分基础 $\mathrm{KP}$、带完整公式隶属归纳的 $\mathrm{KPi}$、$\mathrm{ZF}$ 与 $\mathrm{ZFC}$ 前提。 |
| **Woodin 基数与 $L(\mathbb{R}) \models \mathrm{AD}$** | [LargeCardinal/README.md](../YesMetaZFC/SetTheory/LargeCardinal/README.md)、[LR_AD.md](LR_AD.md) | 主定理适用于任意 $\mathrm{ZFC}$ 模型（允许外部非良基），要求内部有一列递增的 $\omega$ 个 Woodin 基数及其上一个可测基数。 |
| **双平稳塔、$\mathbb{R}^\#$ 与 Woodin $\mathbb{P}_{\max}$** | [Stationary/README.md](../YesMetaZFC/SetTheory/Stationary/README.md)、[PMAX_MAXIMALITY.md](PMAX_MAXIMALITY.md) | $\mathbb{P}_{\max}$ 外部可迭代性与局部 $\Pi_2$-最大性终端定理显式列出 `WellFounded M.mem` 及 Woodin 极限 $\Lambda < \text{可测 } m$。 |
| **Woodin $\Omega$-逻辑与集合论复宇宙** | [OmegaLogic/README.md](../YesMetaZFC/Model/SetTheory/OmegaLogic/README.md)、[Multiverse/README.md](../YesMetaZFC/Model/SetTheory/Multiverse/README.md) | $\Omega$-非紧致性与向上力迫保持仅需任意 $\mathrm{ZF}$ 地模型；$\Omega$-力迫不变性使用 $\mathrm{ZFC}$ + 内部真类个 Woodin 基数；Gitman–Hamkins 复宇宙模型 `gh_model_exists_l` 在 `Consistent ZFC` 下呈现于良基小图背景，复复宇宙模型 `mm_model_exists_l` 要求内外类力迫均带保 $\mathrm{ZFC}$ 限制。 |
| **力迫法、Proper 力迫与超限支撑迭代** | [Forcing/README.md](../YesMetaZFC/Model/Forcing/README.md)、[INDEX.md](../YesMetaZFC/Model/Forcing/INDEX.md) | 泛型商与地模型同处一个 Type universe；支持任意外部非良基地模型。 |
| **算术理论 $\mathrm{Q}$ / $\mathrm{PA}$ / $\mathrm{Z}_2$ 与反推数学** | [ARITHMETIC_STATUS.md](ARITHMETIC_STATUS.md) | 严格区分宿主可执行求值、$\omega$ 模型分类（图灵理想 / Scott 集 / 跳跃理想）、任意非标准模型内部总性与对象理论 `Derives` 推导四层结论。 |

---

## 4. 持续集成（CI）与构建缓存验证

GitHub Actions 工作流（`.github/workflows/lean_action_ci.yml`）在 **Linux x86-64 和 ARM64** 上执行全源与原生构建。

1. 编译主包全部独立 Lean 模块及原生静态/动态库（`--wfail` 零警告门禁）；
2. 生成 `lean` 与 `full` 两类预编译缓存归档，并在干净环境中实际执行解包恢复与 `lake --no-build` 校验；
3. 主分支的两种 Linux 架构均通过后，自动发布与当前提交 SHA 严格绑定的 `cache-<commit>` Release（详见 [CACHE.md](CACHE.md)）。
