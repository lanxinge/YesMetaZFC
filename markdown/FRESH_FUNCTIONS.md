# 理想 Laver 力迫的新鲜函数谱

设 $M\models\mathrm{ZFC}$，$J$ 是 $M$ 中 $\omega^M$ 上包含全部有限集的真理想。若 $G$ 是相对于 $M$ 的任一 $\mathrm{La}(J)^M$ 泛型滤子，那么

$$
\operatorname{FRESH}(\mathrm{La}(J),G)=\{\omega^M\}.
$$

这里的定义域取地面正则基数。函数 $f$ 的值是扩张中的序数。称 $f$ 为新鲜函数（fresh function），是指整张图是新的，而每个真初始段都是旧图。允许 $M$ 在外部非良基，允许 $\omega^M$ 在外部非标准，也不预设扩张保持所考察的基数。

对任意地面序数 $\delta$，还有完整的长度判据

$$
\exists f\in M[G]\ \bigl(f:e(\delta)\to\mathrm{Ord}^{M[G]}\text{ 是新鲜函数}\bigr)
\quad\Longleftrightarrow\quad
M\models\operatorname{cf}(\delta)=\omega.
$$

这里 $e$ 是规范名称给出的地嵌入。$\omega^M$ 满足判据，$(\omega+1)^M$ 不满足。若 $\delta$ 是地面奇异基数，仍按地面共尾度判断。限制到地面正则基数就得到谱等式。

Fischer、Koelbing 与 Wohofsky 在 [原文问题 7.18](https://www.logic.univie.ac.at/~vfischer/fresh_function_spectra.pdf#page=25) 取渐近密度零理想 $\mathcal Z$。上述结论覆盖该特例。更强的结论是相对地面的可数近似性质。若扩张中 $A\subseteq e(D)$，对每个地面可数的 $d\subseteq D$ 都有 $A\cap e(d)$ 是旧集合，则 $A$ 自身也是旧集合。$D$ 可以是任意地面集合。

后续研究见[新鲜函数谱之外](LAVER_OBSERVATIONS.md)与[无穷深处的新东西从哪里开始](LAVER_NOVELTY.md)。后者的命中集、标准截面分界与可预测位置分类已在分支中给出 Lean 模型语义证明。文中另标记了只作纸面推导的命题。

## 1. 直接使用

```lean
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal
open YesMetaZFC.Model.Forcing.Internal.Laver

#check general_l
#check Lv_site_d.generic_l
#check Lv_site_d.extension_spectrum_l
#check Lv_site_d.generic_length_l
#check Lv_site_d.generic_forcing_iff_l
#check Lv_site_d.forces_length_iff_l
#check World.stem_union_l
#check no_fresh_successor_l
#check Lv_site_d.forces_iff_l
#check Lv_site_d.forces_not_l
#check Lv_site_d.forces_approximation_l
#check question_7_18_l
#print axioms fresh_d
#print axioms question_7_18_d
```

`YesMetaZFC.Model.Forcing` 总入口也会导出这些声明。同名的宿主结果在 `YesMetaZFC.Model.Forcing.Laver`，下表中的入口都在 `YesMetaZFC.Model.Forcing.Internal.Laver`。

| 要使用的结论 | 入口与前提 |
|---|---|
| 从地面理想得到完整的树偏序及谱 | [general_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Answer.lean) 只需 `M.Models ZFC`、内部 $\omega$、真理想及含单点的证据 |
| 从包含全部有限集的假设出发 | [paper_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Comparison.lean) 构造完整树、条件序和逐条件判据 |
| 展开地嵌入 | [Lv_site_d.extension_spectrum_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Comparison.lean) 给出扩张满足 ZFC 的证明，识别扩张的自然数和序数，并给出两种长度判据 |
| 使用已有条件集与序关系 | [Lv_site_d.generic_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Answer.lean) 对指定的 `Generic_d` 在 `extension_l` 中判定谱 |
| 逐条件判定 | [Lv_site_d.forces_iff_l、forces_not_l、forces_omega_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Theorem.lean) 以原来的 `Forces_d` 为结论 |
| 任意地面序数 | [Lv_site_d.generic_length_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Lengths.lean) 在商扩张判定，[forces_length_iff_l、forces_no_length_l、name_length_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Theorem.lean) 在地模型判定 |
| 读取泛型见证 | [World.stem_union_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Stems.lean) 给出完整树的树干之并，`no_fresh_successor_l` 排除任意后继长度 |
| 从可数限制恢复函数或集合 | [World.function_approx_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Approximation.lean)、[World.intersection_approx_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/ApproxFormula.lean) |
| 对实数作有限交解码 | [World.trace_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Trace.lean) 直接在商扩张里构造解码集合 |
| 只从 $M\models\mathrm{ZFC}$ 得到 $\mathcal Z$ 特例 | [question_7_18_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Answer.lean) 在地面构造 $\omega,J,F,B,R$，给出严格与非严格两种密度判据 |
| 在原一阶推导核中使用 | [fresh_d](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Theorem.lean) 证明 `Definitional.Project.Derives ZFC fresh_sentence_m`。[question_7_18_d](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Answer.lean) 证明 `Definitional.Project.Derives ZFC question_7_18_m` |

典型调用先用 `obtain ⟨F, B, R, site, full, exact', O, spectrum⟩ := general_l Z o j n`。$F$ 是全部内部有限列，也是最大条件。$B$ 是全部完整前缀树，$R$ 是包含序。`spectrum U G κ` 的左边要求 $\kappa$ 在地面正则，并且商扩张有定义域为其规范像的新鲜函数，右边是 $\kappa=\omega^M$。只需逐条件结论时，直接使用 `site` 和 `exact'`，无需指定 $G$。

下面的例子从含全部有限集的假设出发，不指定泛型就能使用任意序数的判据。

```lean
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal
open YesMetaZFC SetTheory SetTheory.Ideal Model.Forcing.Internal.Laver

example {M : Structure} (Z : M.Models ZFC) (I : kpair_convention_l.Interpretation M)
    {ω J : M.Domain} (o : M.IsOmega ω) (j : Id_ideal_d ω J)
    (fin : ∀ A, M.MemberSubset A ω → Finite_d I ω A → M.mem A J) :
    ∃ F B R, Lv_site_d I ω J F B R ∧ Lp_family_d I ω J F B ∧
      ∀ δ, M.IsOrdinal δ → (Lf_spectrum_d M F B R δ ↔ M.IsCofinality I ω δ) := by
  obtain ⟨F, B, R, site, full, _⟩ := paper_l Z I o j fin
  exact ⟨F, B, R, site, full, fun _ ord => site.name_length_l Z ord⟩
```

## 2. 三个层次如何连接

**地面集合。** [Tree](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Tree.lean) 从条件的树干开始保存锥。每个存活节点，包括树干本身，都立即正分裂。对每个 $A\in J$ 都有一个后继的编号在 $A$ 外。这与直接后继集不属于 $J$ 等价。[Ideal](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Ideal.lean) 通过内部有限归纳证明含单点与含所有内部有限子集等价。

[Full](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Full.lean) 补回树干的真前缀，也可从通常的完整树取锥。若一棵较小的树在大树的单枝部分提前分裂，取一个不等于该枝指定数字的正后继即可矛盾。这给出包含关系的反射。[Transport](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Transport.lean) 构造内部对应表，沿该表双向搬运坐标标签和决定条件。[Presentation](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Presentation.lean) 的 `Lv_site_d` 要求整个条件集统一选用这两种呈现中的一种。

[Comparison](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Comparison.lean) 的 `Lp_family_d.tree_iff_l` 直接在模型内分离每个节点的后继指标集，并用该集合不属于 $J$ 表述条件。`Lv_site_d.atomless_l` 给出每个条件以下没有共同加强的两个条件。这两项核实了[原文第 7.5 节及脚注 19](https://www.logic.univie.ac.at/~vfischer/fresh_function_spectra.pdf#page=24)中的约定。

**泛型商。** [Extension](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Extension.lean) 的 `Fresh_l` 直接测试扩张里的函数性、定义域、各输出为序数、每个真初始段有旧原像，以及整图没有旧原像。`InGeneric_l` 将模型取为 `extension_l`，旧对象关系取为 `Gval_d`。给定一个具体泛型，`generic_iff_l` 对任意内部包含序证明

$$
\text{商扩张中存在长度为 }\kappa\text{ 的新鲜函数}
\ \Longleftrightarrow\
\exists X,C,p\quad X\in\mathrm{Ord}^M,\ p\in G,\ M\models\operatorname{FreshMatrix}(B,\kappa,X,C,p).
$$

这里要求 $\kappa$ 为地面序数。$C$ 是地面三元关系，$C(P,i,x)$ 表示条件 $P$ 在 $i$ 处决定 $x$。矩阵的全定义性以稠密性表述，并要求互斥、向下保持与正则性。它们从实际名称推得，未加入主定理的前提。

[原文定义 1.1 和 1.2](https://www.logic.univie.ac.at/~vfischer/fresh_function_spectra.pdf#page=1) 先在同序数的 ZFC 模型间定义新鲜性，再用某个泛型扩张中的存在性定义谱。`Lv_site_d.extension_spectrum_l` 给出的嵌入满足 $y\in e(a)\leftrightarrow\exists x\in a\ (e(x)=y)$，扩张满足 ZFC，其中的序数恰好是地面序数的像。在外部可数的地模型上，`Lv_site_d.some_generic_l` 还允许任意指定一个条件 $p$，证明有某个包含 $p$ 的泛型见证原文定义的正则长度，当且仅当该长度为 $\omega^M$。

**原生力迫公式。** [Pool](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Pool.lean) 在地面取 $A=\mathcal P(\kappa\times X)^M$。`lf_body_m` 在扩张里读作

$$
\exists f:\check\kappa\to\check X\quad
 f\notin\check A\ \land\
 \forall d\in\check\kappa\ \exists g\in\check A\ (g=f\upharpoonright d).
$$

这里必须用旧幂集的规范像。若在扩张里重新取幂集，所有新图也会落入其中。`params_l` 构造 $A$ 及三个规范名称。`fn_env_l w a t` 的槽位 $0,1,2$ 依次为定义域、值域、旧幂集的名称 $t,w,a$。

[Forces](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Forces.lean) 的 `Lv_site_d.generic_forcing_iff_l` 不经过共尾度判据，给出直接等价式

$$
\begin{aligned}
&\text{商扩张中存在定义域为 }e(\kappa)\text{ 的新鲜函数}\\
&\quad\Longleftrightarrow\quad
\exists X\in\mathrm{Ord}^M\ \exists p\in G\
   p\Vdash\operatorname{FreshGraph}
   (\check\kappa,\check X,\check{\mathcal P(\kappa\times X)^M}).
\end{aligned}
$$

这里的 $p$ 必须在给定的 $G$ 中。由扩张中的函数先取得地面序数界，再对旧图池应用真值定理，反向则由给定的 $p$ 读回扩张中的见证。`World.native_iff_l` 对任意内部包含序给出这一步，只需 ZF。

- 若 $M\not\models\operatorname{cf}(\kappa)=\omega$，每个条件对每个地面序数 $X$ 都迫使上述公式的否定。这包括 $0$、所有后继序数和全部地面正则不可数基数。
- 若 $M\models\operatorname{cf}(\kappa)=\omega$ 且 $\omega^M\subseteq X$，每个条件都迫使上述公式成立。下界可直接取 $X=\omega^M$。
- [可数近似公式](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/ApproxFormula.lean) 使用地面集合 $D$、旧幂集 $\mathcal P(D)^M$ 和旧可数子集族 $[D]^{\le\omega,M}$ 三个参数。`approx_params_l` 构造这组参数和名称。

[Formula](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Formula.lean) 的 `Lf_exact_d` 把参数存在性、逐条件近似判据、所有序数的共尾度分类、正反力迫结论和两种谱等式同时写进原语言。`Lf_statement_d` 还要求完整前缀树呈现存在，并断言每份合法呈现都满足该结论。

[Forces](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Forces.lean) 在可数模型中通过给定条件构造泛型并使用力迫真值定理。[Theorem](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Theorem.lean) 用 `countable_env_l` 对整个闭句作初等反射，最后由 `FirstOrderSemantics.complete_l` 得到原 ZFC 推导。可数性只用于中间模型。没有断言原宇宙内每个模型都已经有外部泛型，也没有假设 ZFC 存在传递模型。

## 3. 内部证明

### 共同的融合命题

令 $D$ 是定义域，$\mathcal D$ 是覆盖 $D$ 的地面测试族。若地面任意至多可数的 $\mathcal V\subseteq\mathcal D$ 都有一个 $b\in\mathcal D$ 使得每个 $a\in\mathcal V$ 满足 $a\subseteq b$，就能用同一个融合证明处理两种情形。

| 定义域 | 测试族 | 地面共同界 |
|---|---|---|
| 正则不可数 $\kappa$ | 所有 $\alpha<\kappa$ | 正则性给出一个包含每个所选前缀的真初始段 |
| 任意地面集合 $D$ | $[D]^{\le\omega,M}$ | 地模型中的可数并仍至多可数 |

写 $\operatorname{Dec}(T,a)$ 表示对每个 $i\in a$ 存在 $x$ 使 $C(T,i,x)$。两个条件在 $a$ 上分歧指它们在某个 $i\in a$ 决定了不同的值。对每个合法矩阵和条件 $p$，有

$$
\left(\forall T\le p\quad\neg\operatorname{Dec}(T,D)\right)
\ \Longrightarrow\
\exists Q\le p\ \exists a\in\mathcal D\
\forall R\le Q\quad\neg\operatorname{Dec}(R,a).
$$

右边的测试集在选出 $Q$ 后固定，对其下所有加强有效。对锥的直接证明见 [Site.obstruction_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Matrix.lean)。完整树通过 `Iso.gap_l` 传递相同的禁止结论。

### 从分歧到局部阻止

1. **制造分歧。** 若 $T$ 没有决定全部坐标，选一个未决定的 $i$。稠密全定义给出决定值 $x$ 的加强。正则性保证不能在 $T$ 下稠密地决定同一个 $x$，于是再找一个决定其他值的加强。取包含 $i$ 的测试集。[Labels](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Labels.lean) 的 `SplitCase` 记录这个反证阶段的数据，它由 [Matrix](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Matrix.lean) 在证明内部构造。
2. **局部化。** 对原树 $T$，称节点 $t$ 为好，若能找到以 $t$ 为干的子树 $Q$ 和一个测试集，使 $Q$ 的每个同干加强都可再普通加强到与 $T$ 的某个同干加强在这个测试集上分歧。将好节点集在 $M$ 内分离。所有节点的见证可以用内部选择表和有限列空间的可数界统一。若某个节点的好后继指标集为正，就可拼接见证树使该节点也好。若树干坏，沿坏节点删去好后继，得到全坏子树。该树下的普通分歧与原树的纯决定比较，至少一侧会反驳纯决定，从而使其树干为好，矛盾。[Graft](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Graft.lean) 和 [Fork](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Fork.lean) 实现这一推理。
3. **有限避让。** 在一个直接后继下，或者某同干子树已经不能再纯决定某个测试集，或者每次纯加强后仍可再纯决定任意测试集。第二种情形可由上一步得到两个在某个测试集上决定相反读数的同干加强。对内部 $k$ 作有限归纳。在第 $k+1$ 步，合并分歧坐标及两个归纳界，比较最后一个禁用答案，选与它分歧的一侧，再避开前 $k$ 个答案。先选界，再量化禁用表。[Avoid](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Avoid.lean) 在模型自己的 $\omega$ 上证明这一步。
4. **选择与拼合。** [Greedy](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Greedy.lean) 用内部依赖选择和有限列并构造一份真实选择表。第 $k$ 个后继只须避开先前至多 $k$ 项。在统一测试集上能纯决定的加强不能保留第一种后继，也不能保留两个第二种后继。[Block](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Block.lean) 从含单点和正分裂推出矛盾。

### 整层修剪和极限

[Layer](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Layer.lean) 按内部绝对长度 $n$ 同时处理该层所有节点，保留长度不超过 $n$ 的节点。比树干更短时对应空层。每层先用 [Choice](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Choice.lean) 的 `bound_l` 统一测试集，再用同一个模型中的选择图替换子树。

[Fusion](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Fusion.lean) 用 `ZFC.indexed_choice_l` 产生模型内部的递减树列，用 `ZF.rel_chain_l` 传递到全部更早指标，并由内部分离和自然数归纳证明保留的节点以后稳定。因此交树中的每个节点仍有正的直接后继集。再统一所有层的测试集。若某个加强能决定这批查询，则看它自己的树干长度，就违反该层已经建立的局部阻止性质。证明没有对任意递减的纯加强链取交。

### 从真实名称到旧前缀

[Name](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Name.lean) 和 [Read](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Read.lean) 用 `fn_name_of_value_l`、`old_value_dense_l` 和关系力迫的正则性，为任意给定的扩张函数构造地面标签表。反方向用 `name_comp_l` 将规范有序对与条件组成名称，得到商扩张中的实际函数。

[Restriction](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Restriction.lean) 证明，函数在 $e(d)$ 上的限制有旧原像，当且仅当同一个泛型里有条件同时决定 $d$ 上的全部读数。关键是在地面分离出一个稠密要求，条件或者决定整段，或者在一位上反驳所声称的旧图。泛型不可能接受相互矛盾的值。[Truth](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Truth.lean) 用另一个地面稠密要求同时处理所有测试集，避免交换“每段各有条件”与“存在一个条件处理所有段”的量词。

[Branch](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Branch.lean) 用树干的实际函数图构造 $\omega$ 长度的见证。任一内部有限长度都能通过延长树干读出，原树干的下一位则能避开任意指定数字。

### 树干之并与长度的边界

[Stems](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Stems.lean) 的 `World.stem_union_l` 直接构造商扩张中的新鲜函数 $b:e(\omega^M)\to e(\omega^M)$。它逐对证明

$$
b(e(i))=e(x)\quad\Longleftrightarrow\quad
\exists T\in G\ \bigl(\operatorname{stem}(T)(i)=x\bigr).
$$

右边的等式要求 $i$ 属于树干的定义域。`World.omega_l` 和地嵌入的成员判据保证扩张的每个自然数都有地面原像，包括从外部看非标准的情形。新对象是这一整张图。若长度是 $\alpha+1$，先决定 $\alpha$ 上的真前缀，再决定末位，就决定了全部坐标，故不可能新鲜。这一排除在任意内部包含序上成立。

[Lengths](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Lengths.lean) 对非零极限序数 $\delta$ 分两种情形。若没有地面可数共尾集，则每族地面可数的真前缀都有真前缀上界。否则那些前缀的长度本身就构成共尾集。因此同一个融合证明排除了新鲜性。

若 $M\models\operatorname{cf}(\delta)=\omega$，[Reindex](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Reindex.lean) 取内部严格递增共尾列 $s:\omega\to\delta$。定义满射 $r:\delta\to\omega$，令 $r(s(n))=n$，像外取 $0$。给定 $\alpha<\delta$，取 $n$ 使 $\alpha<s(n)$，则 $r[\alpha]\subseteq n+1$。因此 $b\circ e(r)$ 的每个真前缀只用到 $b$ 的某段内部有限前缀，整张图却能在 $s$ 的像上恢复全部 $b$。形式证明按 $r$ 拉回地面坐标矩阵，逐项验证互斥、全定义、正则性、前缀旧与整体新。

## 4. 渐近密度零理想

地面以 $A\subseteq\omega$ 及下式刻画 $\mathcal Z$。

$$
(\forall k\in\omega)(\exists m\in\omega)(\forall n\in\omega,\ n\ge m)
\quad |(A\cap n)\times k|\le |n|.
$$

这里的计数、积、单射和阈值都属于地模型。

- [Density](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Density.lean) 证明有限集都满足判据，全集不能满足。后者利用两个标签把 $n+1$ 注入 $n\times 2$，再用内部有限序数的严格比较。
- [Union](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Union.lean) 对 $A\cap n$ 与 $B\cap n$ 比较大小。把并集带来的两部分分别加上不同标签，嵌入较大一方与双倍测试因子的积中。这证明有限并封闭性。
- [Strict](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Strict.lean) 把 $\le$ 改成 $<$。先用 $k+1$ 的判据，再从非空积的末列删去一个点。空积单独处理。两个方向都已证明，`question_7_18_m` 要求同一理想同时满足两种刻画。

## 5. 有限交解码

固定一个地面族 $\langle A_i:i<\kappa\rangle$，每个 $A_i\subseteq\omega^M$。在扩张里取实数 $r$ 并令

$$
S_r=\{i<e(\kappa):r\cap e(A)_{i}\text{ 在扩张中有限}\}.
$$

[World.trace_l](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/Trace.lean) 构造这个集合，证明 $e(\omega^M)$ 是扩张的 $\omega$，并给出每一位的判据。若 $\kappa$ 在地面正则不可数且 $S_r$ 为新，则某个真初始段已经无法由任何地面集合给出相同的成员读数。若 $\kappa=\omega_1^M$，该段在地面可数。这里无需将“标准性”视为可转移的一阶谓词。

## 6. 宿主布尔值证明

原有 [GraphSpectrum](../YesMetaZFC/Model/Forcing/Applications/Laver/GraphSpectrum.lean) 使用命名空间 `YesMetaZFC.Model.Forcing.Laver`。这里的 $\omega$ 用 Lean 的 `Nat` 表示，序数用良序表示。内部证明独立构造有限列、子树、关系和函数图，没有将 `List Nat` 当作任意地模型的有限列空间。

- [Tree](../YesMetaZFC/Model/Forcing/Applications/Laver/Tree.lean) 和 [Presentation](../YesMetaZFC/Model/Forcing/Applications/Laver/Presentation.lean) 给出锥和完整树的序同构。
- [Fusion](../YesMetaZFC/Model/Forcing/Applications/Laver/Fusion.lean) 的 `Tree.approximation_l` 对任意正则开查询族证明可数近似。若每个至多可数批次在某条件下稠密可决定，整个查询族在该条件下稠密可决定。
- [Names](../YesMetaZFC/Model/Forcing/Applications/Laver/Names.lean) 用正则开矩阵 $a_{iy}$ 表示图的坐标真值。限制是旧图的真值为 $\bigvee_{g:J\to Y}\bigwedge_{i\in J}a_{i,g(i)}$。[Graph](../YesMetaZFC/Model/Forcing/Applications/Laver/Graph.lean) 将矩阵装入一幅 `BV_graph`，并用 `bv_mem` 逐项读回。
- [Spectrum](../YesMetaZFC/Model/Forcing/Applications/Laver/Spectrum.lean) 和 [Density](../YesMetaZFC/Model/Forcing/Applications/Laver/Density.lean) 分别给出宿主谱定理及以 `List.range` 计数的特例。[Trace](../YesMetaZFC/Model/Forcing/Applications/Laver/Trace.lean) 直接计算有限交的布尔值。

## 7. 构建与阅读顺序

```powershell
lake --wfail build +YesMetaZFC.Model.Forcing.Applications.Laver.Internal
lake --wfail build +YesMetaZFC.Model.Forcing
lake --wfail build
```

全源检查可用 `python scripts/lean_cache.py build`，它还会枚举默认入口未导入的模块。要重放这里的证明，可以对 Laver 目录逐模块检查，再从空环境重放入口及其依赖。下面限制了并发量。

```powershell
$previous = $env:LEAN_NUM_THREADS
try {
    $env:LEAN_NUM_THREADS = '2'
    lake env leanchecker -v YesMetaZFC.Model.Forcing.Applications.Laver
    lake env leanchecker --fresh YesMetaZFC.Model.Forcing.Applications.Laver
} finally {
    $env:LEAN_NUM_THREADS = $previous
}
```

这两次重放都使用 Lean 自身的内核。[内部模块索引](../YesMetaZFC/Model/Forcing/Applications/Laver/Internal/README.md) 按证明步骤列出依赖。一般定理和密度零实例各自有纯闭句与单独的泛型商定理。`#print axioms` 对两个 `Derives` 结论及两个语义入口均只列出 `propext`、`Classical.choice`、`Quot.sound`。这是宿主 Lean 证明的公理依赖，闭句的对象理论是现有的 `ZFC`。
