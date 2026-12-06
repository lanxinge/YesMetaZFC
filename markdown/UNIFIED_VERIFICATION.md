# 证明边界、可信依赖与全源构建核验

本文档阐明项目中 **“Lean 元层证明”、“一阶对象理论推导”与“模型内部相对化语义”** 三者之间的精确边界，并说明全源构建与持续集成（CI）的核验标准。

- 具体形式化定理与数学前提速查见 [TROPHIES.md](TROPHIES.md)；
- 公共证明接口与自动化策略见 [ENGINEERING.md](ENGINEERING.md)。

---

## 1. 全源构建与核验命令

```bash
# 1. 构建默认公共入口（任何 warning 均会导致构建失败）
lake --wfail build

# 2. 全源构建：直接扫描并编译仓库中全部 Lean 源文件（含未被默认入口导入的独立模块）
python scripts/lean_cache.py build

# 3. 完整原生构建（CI 标准门禁）：在全源构建基础上，同时编译全部原生对象、静态库与共享库
python scripts/lean_cache.py build --native
```

- **动态源文件枚举**：构建脚本直接扫描工作区中的 `.lean` 源文件，模块的重命名、合并或新增无需维护额外的静态模块注册表。
- **核验准则**：构建通过代表当前工作区源码完整通过了 Lean 4 类型检查与内核核验。公开定理的数学前提强度与定义准确性以源码中的实际声明为准。

---

## 当前 Lean 公理边界

阅读与调用本项目中的定理时，请严格区分以下三个语义层次：

| 层次 | 数学含义与表现形式 |
| --- | --- |
| **1. Lean 元层（Host Metatheory）** | Lean 4 宿主环境中的类型、证明项及其对内核基础公理（`propext`、`Quot.sound`、`Classical.choice`）的依赖。 |
| **2. 一阶对象理论层（Object Theory）** | 对象语言中的 $\mathrm{Q}$、$\mathrm{PA}$、$\mathrm{Z}_2$、$\mathrm{KP}$、$\mathrm{KPi}$、$\mathrm{ZF}$、$\mathrm{ZFC}$ 等形式公理系统；定理受显式的模型满足前提（`M.Models Γ`）或一阶语法推导（`Derives Γ φ`）约束。 |
| **3. 模型内部相对层（Internal / Relative Models）** | 固定背景模型 $\mathcal{M}$ 内部通过公式或集合编码构造的相对结构及其满足关系，如可构造宇宙 $L$、规范内模型 $L(\mathbb{R})$、$\mathrm{HOD}$、力迫泛型商 $\mathcal{M}[U]$ 以及模型内部的集合结构码 $(X, R)$。 |

### 1.1 元层经典推理与对象理论选择公理的区分
- **宿主 `Prop` 经典推理 $\neq$ 对象模型选择公理（AC）**：在 Lean 元层证明一个对象模型满足某性质时，在宿主 `Prop` 命题层使用经典排中律（因而在 `#print axioms` 中出现 `Classical.choice`），**绝不等于**假设所研究的对象模型 $\mathcal{M}$ 满足集合论选择公理 $\mathrm{AC}$。对象模型是否假定 $\mathrm{AC}$，完全由定理参数是 `hZF : M.Models ZF` 还是 `hZFC : M.Models ZFC` 决定。
- **宿主 `Prop` 存在性 $\neq$ 宿主 `Type` 数据选择**：反过来，证明了宿主命题 `∃ x, P x` 也不自动成为 `Type` 层可引用的函数或模型载体数据。本库严格控制 `noncomputable` 的使用：在通用模型底座、算术子库等模块中，配对、商与同构逆均通过显式关系图或携带逆映射的数据结构实现，不借用 `Classical.choose` 构造全局不可计算的模型载体。

### 1.2 零自定义公理与零隐藏缺口
- 全库生产代码**不引入任何自定义 `axiom`**，也不通过虚空假设或伪造实例掩盖未完成的证明；开发过程中的未完成分支只允许用显式 `sorry` 标记（而 `lake --wfail build` 会直接拒绝任何含 `sorry` 警告的构建）。
- 如需单独审查某个终端定理的元层公理依赖，可在本地临时文件中使用 `#print axioms <定理名>` 结合其类型签名核对（临时探针文件不提交进正式源码树）。

---

## 2. 句法推导（`Derives`）、模型满足（`Models`）与非标准模型

1. **`Derives` 与 `Models` 的边界**：
   - `Derives Γ C φ` 是一阶 Hilbert 推导核中的纯句法推导结论；
   - `M.Models Γ` 是结构 `M` 在指定语义下满足理论 `Γ` 的模型论结论。
   - 模型语义定理不会自动转化成指定算术编码下的对象内部证明树；从相对模型性导出外部模型性，或从模型真值经完备性导出 `Derives`，都必须调用显式形式化的传输或完备性定理。
2. **外部非良基与非标准内部 $\omega$**：
   - 任意满足 $\mathrm{KP}$ / $\mathrm{ZF}$ / $\mathrm{ZFC}$ 的一阶模型 $\mathcal{M}$，其内部自然数集 $\omega^{\mathcal{M}}$ 不假定与宿主 `Nat` 同构，其隶属关系 $\in^{\mathcal{M}}$ 也不假定在宿主层良基。
   - 因此，模型内部的超限归纳或自然数归纳**只能作用于可由对象语言公式表达（因而可分离）的性质**，不能将宿主层的任意外部谓词直接代入对象理论的归纳或分离模式。
3. **局部测试壳与完整 ZF 模型的区分**：
   - 在大基数、力迫与凝聚证明中，由有限公式反射或可数 Skolem 闭包构造的局部传递壳（如 $N \prec H(\chi)$ 或吸收测试壳 $P$）仅携带已显式证明的有限反射、有界分离或统一化证书，不会在未被证明的情况下被当作满足完整 $\mathrm{ZF}$ 的模型使用。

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

1. 编译全部独立 Lean 模块及原生静态/动态库（`--wfail` 零警告门禁）；
2. 生成 `lean` 与 `full` 两类预编译缓存归档，并在干净环境中实际执行解包恢复与 `lake --no-build` 校验；
3. 主分支的两种 Linux 架构均通过后，自动发布与当前提交 SHA 严格绑定的 `cache-<commit>` Release（详见 [CACHE.md](CACHE.md)）。
