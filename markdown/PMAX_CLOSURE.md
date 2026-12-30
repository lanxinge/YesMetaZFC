# Pmax 模型序列的可迭代性与可数闭性

[源码与定理入口](../YesMetaZFC/SetTheory/Pmax/Closure/README.md)

本文证明从实际的 Pmax 下降链产生的模型序列可迭代，并由此构造该下降链的下界。
采用规范函数和完整迭代历史的路线；不使用 sharps、不可分辨元、一般的
Π¹₂ 正确性定理或迭代见证唯一性定理。第 11 节记录已落地的 Lean 证明和剩余接口。

本稿是 [Pmax 最大性主线](PMAX_MAXIMALITY.md) 的闭性模块。
下述存在性输入的削减只针对本模块；最大性所需的任意 A 的可迭代性、HC 正确性、
名称覆盖及 NS 识别由最大性主稿另行构造，不能由本模块的闭性结论代替。

证明的存在性边界是：最后需要一个包含指定可数数据包的 Pmax 预条件。
这一输入现由 [最大性稿 §7—8](PMAX_MAXIMALITY.md#7-真实非平稳理想的准备) 的实际准备与条件构造提供；
本文保留闭性模块自身的较弱背景，不重复上游表示及 NS 准备。
第 9 节给出该定理对本数据包的具体实例化，而不把“存在足够好的模型”留作未说明的假设。

## 1 对象与前置边界

记 HC 为遗传可数集。背景先取 ZF＋ACω(ℝ)，其中 ACω(ℝ) 表示实数集族的可数选择。
它在本文只用于把可数个可数对象统一编码，以及在可数阶段保持可数性。
给定统一枚举后的各个局部构造不再调用背景选择。
具体地，对每个遗传可数对象取其非空实数码集；ACω(ℝ) 选出一列码，
用 ω×ω 的固定枚举把它们合成一个码。同样的方法证明可数个可数序数的上确界仍可数。

条件模型采用 Larson 的 ZFC° 呈示。ZFC° 是
ZFC 去掉幂集与替换、加上“𝒫(𝒫(ω₁)) 存在”和文献规定的可定义树极大分支模式；
选择公理按“每个集合与某个序数等势”解释。该模式提供这里所用的 ω₁ 长构造。
这是一套固定的文献基础理论，不是为本证明另设的抽象能力参数。
本文逐项降低具体引理的前提，不声称已经证明 ZFC° 是最弱可能的条件理论。
其精确定义与超幂基础见 [H，第 1 节](https://paulblarson.github.io/pmhand.pdf#page=7)。

使用集合内理想版本的条件

$$
p=(M,I,a),\qquad \kappa_M=\omega_1^M.
$$

其中 M 是可数传递的 ZFC°＋MAω₁ 模型；I∈M，且 M 认为 I 是 κ_M 上的正规、
包含所有有界集的真理想；(M,I) 泛型可迭代；a∈𝒫(κ_M)^M。
历史参数条款按模型内部解释：某个 x∈ℝ^M 满足

$$
M\models\omega_1=\omega_1^{L[a,x]}.
\tag{1.1}
$$

若把条件写成外部的 κ_M＝ω₁^{L[a,x]}，另使用
[L，引理 7](https://www.math.cmu.edu/~eschimme/Appalachian/LarsonNotes.pdf#page=5)
的可迭代模型 L[A] 正确性引理
作记法转换；闭性论证本身只使用 (1.1)。本文不处理把 I∈M 进一步弱化为 amenable
外部谓词的版本。

加强方向规定为

$$
(N,J,b)<(M,I,a)
$$

当且仅当 p∈HC^N，且 N 中有一条实际泛型迭代历史 ℋ，其末映射
e∶(M,I)→(M',I') 满足

$$
e(a)=b,\qquad I'=J\cap M',\qquad e(\kappa_M)=\kappa_N.
\tag{1.2}
$$

最后一个等式不增加加强关系的要求。若 e(κ_M)<κ_N，则前者作为 κ_N 的有界集，
由理想限制等式属于 I'，与 I' 为真理想矛盾；若 κ_N<e(κ_M)，交换两侧得到同样矛盾。

历史包括每个模型、每个泛型超滤子、全部过渡映射和极限的商投影，不只包括末映射。
已经证明良基的模型使用其唯一传递坍塌；比较两条历史的共同初段时也采用这个呈示。
普通泛型迭代在后继处只使用该阶段模型自己拥有的函数，在极限处取直接极限。
“可迭代”量化所有这些实际迭代，直到背景的 ω₁；不把可迭代性解释成选定一条良好的运行。

以下使用单模型迭代的基本事实：源内函数的 Łoś 定理、临界点为源的 ω₁、旧 HC
逐点固定、实际泛型扩张不增加序数，以及直接极限的生成与同余性质。
还使用条件理论中的可数关系坍塌和有界良序坍塌。这些是单模型超幂与集合论基础，
不包含本文要证明的模型序列可迭代性。

下面将一个常用的较强结论削弱到实际所需的形式。设 P 是良基阶段，
δ＝ω₁^P，U 是 P-泛型，且相应超幂良基。则

$$
\omega_1^{\mathop{\mathrm{Ult}}\nolimits(P,U)}<\mathop{\mathrm{Ord}}\nolimits\cap P.
\tag{1.3}
$$

确实，δ^δ 中的源内函数是 P 内的一个集合：函数图可以编码为 δ 的子集。
在 P[U] 中，以源内 δ 值函数为载体，取“在 U 的一个大集上严格小于”的关系。
它由有界乘积上地面代表对的检查名字构成。把落在常值类 j(δ) 以下的代表在 δ 外
截成固定旧值，可见这份关系在真实后继的传递呈示中有满像 j(δ)，而关系正是该满像上
序数隶属的拉回。每个命名非空子集都有关系极小元，因而可保留重复代表。

弱扩张保有 KP 与全分离。等号在闭名称支撑上用双模拟计算。先分离所有存在双模拟
见证的条件和名称三元组，对每个三元组收集一个有界证书，再取这些证书的并。
由此得到原子力迫真值，并按公式归纳得到全分离。对 Δ₀ 收集，输入名称和有限参数
先进入同一个闭支撑。每个输入子名称和条件只需收集一份可在其下成立的有界真值证书，
证书记载输出名、两者的共同支撑和等号表。对实际输入，取一个接受其见证的条件。
这个条件以下，已收集证书的见证条件稠密。泛型遇到其中一个，实际输出就在汇集所有
证书输出名所得的解释集合内。

在这同一个弱扩张中坍塌前述比较关系。对外部序数 (v<j(delta)) 作归纳，所有
取值为 (v) 的代表在坍塌图中都取 (v) 的规范值。因为每个更小序数都有代表，
并且原比较精确反映严格隶属，坍塌的全像恰为 (j(delta))。

任何实际序数名的值都是旧序数。取地面中的一个传递集合容纳名字，坍塌其严格传递
成员关系。传递性使各坍塌值本身成为序数，任何子名字的坍塌值都严格下降。
按子名字归纳，若名字的值是序数，它便被这个地面秩界住。由此将 (j(delta))
拉回 (P)，得到 (1.3)。

## 2 先处理困难处：规范函数以下的整个初段

本节不假设整个超幂良基。

设 N₀⊂N₁⊂⋯ 是可数传递模型，均有同一个 ω₁＝κ，且 N_i∈N_{i+1}。
设 J_i 是 N_i 的正规理想，并且

$$
J_i=J_{i+1}\cap N_i.
\tag{2.1}
$$

令

$$
X=\bigcup_iN_i,\qquad
\mathcal A=\bigcup_i\mathcal P(\kappa)^{N_i},\qquad
\mathcal J=\bigcup_iJ_i.
$$

所有有限组参数都属于某个共同的 N_m，故 𝒜 是布尔代数，𝒥 是其上的真理想。
取 𝒜 上避开 𝒥 的超滤子 U，并要求它对 X 中的每个递减函数正规：若 B∈U，
r∈X，r∶B→κ 且 r(ξ)<ξ，则某个纤维 r⁻¹{η} 属于 U。
特别地，U 包含每个 N_i 中的 club 及所有尾集。

第 i 行的代表族必须取为

$$
F_i=\{f\in X:f\colon\kappa\longrightarrow N_i\}.
\tag{2.2}
$$

允许 f 属于比 N_i 更高的某一行。令 F＝⋃_i F_i，在同一个 F 上定义

$$
f\sim_U g\iff\{\xi:f(\xi)=g(\xi)\}\in U,
\qquad
[f]_U\ E_U\ [g]_U\iff\{\xi:f(\xi)\in g(\xi)\}\in U.
\tag{2.3}
$$

原始第 i 行 N_i^U 是 F_i 在这个共同商中的像。所有代表的相等、隶属真值集都在
某个共同的 N_m 中，故 (2.3) 有意义。

**引理 2.1（完整代表与内部模型的像）。** 这些商满足：

1. N_i^U 在共同商中对成员封闭；
2. 若 i<k，则常值代表 [c_{N_i}] 在第 k 行中的全部成员恰是 N_i^U；
3. 常值映射 j_i∶N_i→N_i^U 初等，且各行的映射在交集上一致。

**证明。** 若 [g] E_U [f] 且 f∈F_i，则在一个 U-大集上 g(ξ)∈N_i。
把其余点的值改成 ∅，就得到 F_i 中的等价代表，证明第一项。
同一截断证明

$$
[f]\ E_U\ [c_{N_i}]\iff [f]\in N_i^U,
\tag{2.4}
$$

从而得到第二项。

对第三项，固定公式 φ 及有限个 F_i 代表。取足够高的 N_m，使 N_i、代表函数都属于 N_m。
相对 N_i 的真值集由 N_m 中的分离得到。存在量词的见证在 N_m 中按 N_i 的一个良序
逐点取最小值，所得函数仍以 N_i 为值域且属于 X，因此属于 F_i。
对 φ 归纳即得完整 Łoś。代入常值代表得到初等性。所有行使用同一个商，常值映射自动一致。□

成员满性在极限处也保持。若极限中某个元素属于内部对象 j(N_i)，把该元素与 j(N_i)
一起放到一个共同阶段，再反映这一个原子成员断言，就得到该阶段第 i 行中的代表。
因此内部对象 j(N_i) 的全部成员，恰是第 i 行的直接极限；不会在极限处多出未覆盖的成员。

特别地，必须使用 (2.2)，才有内部模型的像等于整行超幂这一恒等式。
只用 f∈N_i 会丢掉 (2.4) 所要求的成员。

**引理 2.2（规范函数的局部序同构）。** 设 κ、γ 及满射 π∶κ→γ 属于某个 N_m。
定义

$$
g_\pi(\xi)=\mathop{\mathrm{otp}}\nolimits(\pi[\xi]),\qquad
f_\eta(\xi)=\mathop{\mathrm{otp}}\nolimits(\pi[\xi]\cap\eta)\quad(\eta<\gamma).
\tag{2.5}
$$

在 X 中的实际序数值代表所形成的商中，映射

$$
\eta\longmapsto[f_\eta]_U
\tag{2.6}
$$

是 γ 到 [g_π]_U 以下整个初段的序同构。

**证明。** 对 η<γ，尾段上有 $\eta\in\pi[\xi]$，故 f_η(ξ)<g_π(ξ)。
对 η<ζ<γ，包含 η、ζ 的尾段上有 f_η(ξ)<f_ζ(ξ)，所以 (2.6) 严格保序。

设 [h]_U<[g_π]_U。截断一个 U-小集后，可以把 h 当作源中的序数值函数。
在 B＝{ξ:h(ξ)<g_π(ξ)}∈U 上，令 y_ξ 为 $\pi[\xi]$ 中序位 h(ξ) 的唯一元素，并定义

$$
r(\xi)=\min\{\nu<\xi:\pi(\nu)=y_\xi\}.
\tag{2.7}
$$

π、h 属于某个共同的 N_k，故 B、r 及上述唯一取值函数也在 N_k 中。
正规性给出 ν，使 r(ξ)＝ν 在某个 U-大集上成立。
置 η＝π(ν)，该大集上 h(ξ)＝f_η(ξ)，故 [h]_U＝[f_η]_U。□

这个证明只使用相对超滤性、尾集、源内正规性，以及 (2.5)、(2.7) 的实际函数构造。
不使用 precipitousness、泛型性、背景中的可数完备性或整个商的良基性。

**推论 2.3（共尾的良序初段）。** 若某个商序数段 C 被一族 [g_{π_i}] 共尾覆盖，
且 π_i 的值域序数为 θ_i，则 C 良序，序型为 sup_i θ_i。

**证明。** C 是这些已知良序初段之并。任取非空 B⊆C，取 b∈B 并取一个包含 b 的初段；
B 在该初段中的最小元也是 B 在 C 中的最小元。各初段的序型由引理 2.2 给出，
它们按初段相容，故整个序型为其上确界。这里无需把“不良基”转换成下降 ω 链。□

## 3 完整历史为什么给出共尾规范函数

先在一个满足上述条件理论的传递工作模型 W 内论证。令 κ＝ω₁^W。
假设 W 中有普通泛型迭代历史

$$
\mathcal H=\langle P_\xi,U_\xi,e_{\xi\eta}:\xi\leq\eta\leq\kappa\rangle,
$$

其初始模型在 W 中可数，末模型为 N，末临界序数为 κ。
所有 ξ<κ 处的 P_ξ 在 W 中可数。置 δ_ξ＝ω₁^{P_ξ}、θ_ξ＝Ord∩P_ξ、θ＝Ord∩N。
取 W 中的满射 π∶κ→θ，并使用 (2.5) 定义 g_π。

**引理 3.1（历史给出的严格支配）。** 对每个 h∈N∩{}^κκ，W 中存在 club C⊆κ，
使 h(ξ)<g_π(ξ) 对所有 ξ∈C 成立。

**证明。** 临界序列 δ_ξ 严格递增并在极限连续。
对 ξ<κ，置

$$
A_\xi=e_{\xi\kappa}[\theta_\xi]\subseteq\theta.
$$

(A_ξ) 是连续递增的可数集族，且并为 θ；($\pi[\xi]$) 也是这样的族。
在弱工作模型中使用可数有界性时，可直接从 Hartogs 判据推出这一点。对序数列的每个
取值收集一个可数注入，用所得候选集的序数枚举统一选取。再把列指标与注入值配成自然数。
若列共尾于 κ，每个 κ 以下的序数都出现在这份部分自然数枚举中。取最小原像就把 κ
注入 ω，矛盾。
对每个 ξ，取足以同时容纳 A_ξ 与 $\pi[\xi]$ 的较晚阶段。
在这个索引函数的闭包点上，两族相等。再与 δ_ξ＝ξ 的 club 相交，得到 club C₀，满足

$$
\delta_\xi=\xi,\qquad \pi[\xi]=A_\xi,\qquad
g_\pi(\xi)=\theta_\xi\quad(\xi\in C_0).
\tag{3.1}
$$

给定 h，取 β<κ 及 h_β∈P_β，使 h＝e_{βκ}(h_β)。直接极限的原子反映保证
P_β 认为 h_β∶δ_β→δ_β。
对 ξ∈C₀ 且 ξ>β，尾映射 e_{ξ+1,κ} 固定 δ_ξ 和 δ_{ξ+1} 以下的序数，故

$$
h(\xi)
=e_{\beta,\xi+1}(h_\beta)(\delta_\xi)
<\delta_{\xi+1}
<\theta_\xi
=g_\pi(\xi).
\tag{3.2}
$$

倒数第二个不等式正是 (1.3)，应用于历史中的那一次实际泛型超幂。□

现在回到第 2 节的模型序列，并假设对每个 i，N_{i+1} 中保存了如下实际历史：

$$
\mathcal H_i:(M_i,I_i)\longrightarrow(N_i,J_i),
\qquad\mathop{\mathrm{lh}}\nolimits(\mathcal H_i)=\kappa,
\tag{3.3}
$$

其中 M_i∈HC^{N_{i+1}}，且原始 (M_i,I_i) 可迭代。
还要求 N_i∈H(κ⁺)^{N_{i+1}}。
第 6 节将从原下降链实际产生所有这些对象，(3.3) 不是另加的可迭代性替代品。

令 θ_i＝Ord∩N_i。由于 N_i 在 N_{i+1} 中大小至多 κ，可以在 N_{i+1} 中取
π_i∶κ→θ_i 满射，并令 g_i＝g_{π_i}。它是 κ→κ 的函数：每个 ξ<κ 在 N_{i+1}
中可数，所以 $\pi_i[\xi]$ 的序型小于 κ。

引理 3.1 给出

$$
\forall h\in N_i\cap{}^\kappa\kappa\quad h<_{\mathrm{club}}g_i.
\tag{3.4}
$$

相应的 club 属于 N_{i+1}，因此属于 U。任何 X 中的 κ→κ 代表都属于某个 N_i，
故 ([g_i]_U) 在共同的新临界序数段 j(κ) 下共尾。
由引理 2.2 和推论 2.3 得到实际序型恒等式

$$
\boxed{\mathop{\mathrm{otp}}\nolimits(j(\kappa))=\sup_{i<\omega}\theta_i.}
\tag{3.5}
$$

这里左侧表示原始商中由 j(κ) 指定的成员初段。
得到 (3.5) 时，尚未假设任何整行 N_i^U 良基。

## 4 从临界初段良基解码整条历史

本节解释 (3.5) 为什么足以恢复整个模型的良基性。

**引理 4.1（内部 HC 的真实解码）。** 设 S 是可能不良基的集合关系模型，满足条件理论。
若 S 的 ω₁ 以下的序数关系是真实良序，则 S 内部的每个 HC 对象，在其实际成员域上良基，
并有唯一的传递解码。
这里的初段包括 ω₁^S 的全部 S-成员及继承关系，不是从中另取一个良基子集。

**证明。** 先由自然数位于该良序初段内，得到 S 的 ω 是标准 ω。
条件理论对内部遗传可数对象 x 给出一个传递闭包的秩函数，其值落在某个
γ<ω₁^S 内。此处只用可数关系的秩与坍塌：可用 x 的可数成员关系的下降尝试树，
再取其可数良序秩。
S 中的函数图和严格下降方程在实际关系结构中仍成立；目标 γ 已是真实良序。
故实际成员关系良基。外延性给出唯一传递坍塌。
对包含有限组对象的共同传递闭包坍塌，保证各次解码在交集上相同。□

正规超幂固定源的旧 HC，可直接验证而不预设目标良基。
若源中 e∶ω→x 满射，且 [f]∈[c_x]，取 f(ξ) 的最小 e-编号。
该编号函数在 ξ>ω 上递减，正规性使它模 U 为常值。
于是 [c_x] 的每个成员都是某个 [c_y]（y∈x）。沿源的良基成员关系归纳，
常值映射在旧 HC 上就是通常的恒等识别。极限阶段保留同一识别。

**引理 4.2（历史解码）。** 设 (3.3) 的模型序列已经进行某段同时迭代。
记原始目标行为 N_i'，共同临界初段为 κ'，搬运后的历史对象为 ℋ_i'∈N_{i+1}'。
假设 κ' 是真实良序且其序型不超过背景 ω₁。则每个 N_i' 良基。

**证明。** 对固定 i，把 N_{i+1}' 看作原始关系模型 S。
源模型中的以下陈述通过初等性保持：

- ℋ_i' 是长度 κ' 的普通泛型迭代历史；
- 起点是原来的 (M_i,I_i)，每个严格早于末端的阶段及其历史前缀都内部遗传可数；
- 末端按直接极限定义，其模型是 S 内部由 N_i' 对应对象指定的全部成员。

起点确实是原来的 M_i：M_i 及其可数码属于旧 HC，已由上面的直接论证固定。
引理 4.1 真实解码每个 ξ<κ' 处的模型、超滤子、映射和历史前缀。
这些对象间的断言逐项绝对：泛型性量化源模型中的稠密集，函数代表来自该源模型，
后继处的相等与成员由真值集决定，极限处的核与关系由共同后继决定。
它们的量词都限制在已经解码的具体对象中。
因此解码结果是一条真正的普通泛型迭代，而非仅由 S 宣称存在的迭代。

形式化中，可先把共同 HC 截面与临界初段并成一个良基初段，再在原成员关系下上升有限层。
每层用分离取全部前驱都在前一层的对象。若给定非空子集与前一层相交，则先在交集中取极小元，
该元的所有前驱仍在前一层；若不相交，则子集中的任一元素已极小。
由此，旧载体及其滤子至多上升一层，Kuratowski 有序对坐标再上升两层，
关系或函数图至多上升三层，含载体与关系图的模型码至多上升五层。
四张严格前段限制表和新的量词界也在这个有限扩张中。模型表的条目以阶段和模型码为坐标，
因此整张表至多上升八层。在这个扩张上一次坍塌，便能沿同一张图运输完整有界证书。

末端不能再用“它属于内部 HC”处理。改用极限的实际生成性质：每个末端元素来自某个
ξ<κ'；两代表相等或有成员关系，当且仅当它们在某个共同后继相等或有成员关系。
引理 2.1 的成员满性保证这里覆盖 N_i' 的全部元素。
故原始关系 N_i' 与这条真实历史的直接极限同构。
原始 (M_i,I_i) 的可迭代性遂证明 N_i' 良基。□

这一论证中，N_{i+1}' 本身可以尚未证明良基。
只先坍塌它内部的 HC，并用直接极限处理不属于 HC 的末端，因而没有循环使用结论。

**历史延长及指定种子。** 特别考虑一次同时超幂 u，旧共同高度为 κ，新高度为 κ'。
在搬运历史 u(ℋ_i) 中，每个 ξ<κ 处的旧历史前缀属于旧 HC，故被 u 固定；
κ 处的直接极限就是原来的 N_i。若 z∈N_i，写 z＝j^{ℋ_i}_{ξκ}(y)，ξ<κ，
则 y 属于旧 HC，因而

$$
j^{u(\mathcal H_i)}_{\kappa\kappa'}(z)
 =j^{u(\mathcal H_i)}_{\xi\kappa'}(y)=u_i(z).
\tag{4.1}
$$

这把同时商的行映射识别为一条真实普通历史的尾映射；尾段可能有多步。
若 E∈𝒫(κ)^{N_i} 且 E∈U，正规种子判据给 κ∈u_i(E)。
尾段的第一步滤子 g_i 因而含 E：后续映射的临界点大于 κ，保持这一成员判定。
事实上同一论证给 g_i＝U∩𝒫(κ)^{N_i}。
此处的行泛型性由完整旧历史与引理 4.2 推出，不能从任意模型序列的正规性单独推出。
这保证后面带指定正集的同时商，确实把指定种子写进原条件的普通泛型历史。

## 5 带实际历史的模型序列可迭代

同时迭代在后继阶段使用第 2 节的完整代表族及任意允许的 X-正规超滤子；
极限阶段逐行取直接极限。记其第 α 阶段为 (N_i^α,J_i^α)，共同临界初段为 κ_α。
每个阶段都保存 ℋ_i^α，即原始历史 ℋ_i 的像。

**定理 5.1。** 满足 (2.1)、(3.3) 及其中实际大小要求的模型序列，在所有长度至多
背景 ω₁ 的同时迭代中良基。

**证明。** 对阶段 α 作超限归纳，同时证明全部行良基、历史正确保存、κ_α 为真实序数。

零阶段已给定。

若 α＝β+1，则归纳假设允许在第 β 阶段的传递模型中应用第 3 节。
引理 2.1 搬运所有历史和理想相容性，且 (3.5) 给出

$$
\kappa_{\beta+1}=\sup_i(\mathop{\mathrm{Ord}}\nolimits\cap N_i^\beta).
\tag{5.1}
$$

因此新临界初段良基。若 β<ω₁，前面的全部行仍可数，故右侧为可数序数。
引理 4.2 现在证明全部新行良基。坍塌后，搬运后的 ℋ_i 正是新的实际历史。
H(κ⁺) 中的大小断言、共同 ω₁ 以及理想的限制等式都从上行的初等性保持。

设 λ 是极限。先只看 κ_λ 以下的原始商。
其中的每个元素都由某个阶段 β<λ 的 ξ<κ_β 表示。
从 β 起的所有映射固定 ξ；反过来，每个 κ_β 都在下一阶段作为种子出现，并被后续映射固定。
因此该初段直接识别为

$$
\kappa_\lambda=\sup_{\beta<\lambda}\kappa_\beta.
\tag{5.2}
$$

这是具体的良序识别，无需先证明整行的直接极限良基。
对 λ<ω₁，右侧可数；对 λ＝ω₁，由各早期阶段可数及临界序列严格递增，右侧恰为 ω₁。
直接极限的初等性保存 ℋ_i，故引理 4.2 再次适用，证明全部行良基。□

这里处理了可数共尾极限；没有使用错误的命题“良基模型的任意可数直接极限良基”。
也没有把普通有限定向性当作可数定向性。

## 6 从下降链实际构造上述序列

取严格下降链 p₀>p₁>⋯，其中 p_n＝(M_n,I_n,a_n)，κ_n＝ω₁^{M_n}。
由 p_n∈HC^{M_{n+1}} 可知 κ_n<κ_{n+1}；同一个可数枚举向上传递，也给出
p_i∈HC^{M_j}（i<j）。
首先只选相邻加强的实际历史 ℋ_{n,n+1}∈M_{n+1}，记其末映射为 e_{n,n+1}。
统一可数码给出每个 M_{n+1} 的枚举，可以取枚举中第一个合法见证。
Lean 实现使用既有的同末参数历史唯一性，按原条件码收集模型、箭头、滤子和高度四列。

对 i<j，递归定义

$$
\mathcal H_{i,j+1}=e_{j,j+1}(\mathcal H_{i,j}),
\tag{6.1}
$$

并用 e_{i,j} 表示它的末映射。每条 ℋ_{i,j} 的长度为 κ_j：在 M_j 内，所有较早
阶段可数；末模型的 ω₁ 却是 κ_j，因此长度不可能小于 κ_j，严格增长的临界序列又排除更长长度。

M_i∈HC^{M_j}，故后面的映射固定 M_i。由函数求值的初等保持，从 (6.1) 归纳得到

$$
e_{i,k}=e_{j,k}\circ e_{i,j},\qquad
\mathcal H_{i,k}=e_{j,k}(\mathcal H_{i,j})\quad(i<j<k).
\tag{6.2}
$$

这里 e_{i,j} 的值域是 M_j 中的一个传递子模型；没有把这个值域误当作整个 M_j，
也没有断言包含映射对 M_j 初等。

对 ξ<κ_j，ℋ_{i,j} 的 ξ 阶段及此前的历史在 M_j 中遗传可数，所以被
e_{j,j+1} 固定。在 κ_j 处，两条历史都取先前同一系统的直接极限。
因此 ℋ_{i,j+1} 真正延长 ℋ_{i,j}；不只是两条历史具有可交换的末映射。

置

$$
\kappa=\sup_n\kappa_n,\qquad a=\bigcup_n a_n.
$$

对每个固定 i，把不断延长的 ℋ_{i,j} 在 κ 处补上直接极限，得到实际普通泛型迭代

$$
\mathcal H_i:(M_i,I_i)\longrightarrow(N_i,J_i).
\tag{6.3}
$$

因为 κ 可数且 (M_i,I_i) 可迭代，N_i 是可数传递模型。
由于每次临界点以下保持，a_{n+1}∩κ_n＝a_n，故 ℋ_i 的末映射把 a_i 送到 a。

把初始对象 ℋ_{i,i+1}∈M_{i+1} 沿 ℋ_{i+1} 的根腿搬运。两份末历史都有精确的临界像 κ 和参数像 a，
按同末高度、同末参数的原历史唯一性识别四张图及末箭头，得到 (6.3) 的完整历史。
于是

$$
\mathcal H_i\in N_{i+1},\qquad
M_i\in HC^{N_{i+1}},\qquad
N_i\in H(\kappa^+)^{N_{i+1}}.
\tag{6.4}
$$

最后一项来自上方工作模型中的实际计数图：在 M_{i+1} 内有界收集旧行的计数图，把阶段编号与行内编号配对，
按原直极限的满覆盖把末载体注入 κ_{i+1}。将这个注入沿同一根腿搬运到 N_{i+1}，得到 N_i 到 κ 的内部单射。
初始加强见证的理想限制等式沿 ℋ_{i+1} 搬运，给出

$$
J_i=J_{i+1}\cap N_i,\qquad \omega_1^{N_i}=\kappa.
\tag{6.5}
$$

因此第 5 节所要求的历史、大小和相容性全由原下降链产生。
定理 5.1 证明这一实际序列可迭代。

## 7 正规超滤子的构造与目标理想的对齐

**引理 7.1（含指定正集的正规超滤子）。** 对第 2 节的可数模型序列和任意
A∈𝒜∖𝒥，存在一个 X-正规超滤子 U，避开 𝒥 且包含 A。

**证明。** 固定 X 的枚举，同时枚举其全部布尔决定任务和部分递减函数任务。
从 A 出发构造正集的下降列。
决定 B 时，在当前正集的 B 部分与补 B 部分中选一个正的部分。
处理 r∶B→κ 时，若当前正集在 B 外的部分为正，则取这一部分；否则在 B 内取一个
正的 r-纤维。该纤维存在，因为所有当前参数都属于某个共同 N_m，且 J_m 正规。
纤维的指标可以取最小序数，布尔分支按固定优先次序选择。

由这列生成的向上滤子决定全部 𝒜，且不含 𝒥 中的集。
若 B 最终属于滤子，处理 r 时不可能选中与 B 不交的部分，因此存在 U-大的常值纤维。
这就给出所需正规性。递归每步有指定选择，无需背景 DC。□

这里构造的是模型序列并代数上的正规超滤子，不要求它对每一行的商偏序泛型。
单模型泛型迭代还须命中该模型的全部稠密集；最大性稿 §8.1 对其实际单模型构造另行加入这些任务。
各行幂集未必相同，不能把某行的稠密族直接当作整个并代数的预稠密族。

下一引理在一个传递的工作模型 K 内进行，记 Ω＝ω₁^K，J 为 K 中 Ω 上的正规真理想。

**引理 7.2（可数序列对齐目标理想）。** 若 K 认为第 2 节意义下的一个可数模型序列可迭代，
则 K 中存在长度 Ω 的同时迭代 j，末行满足

$$
j(\kappa)=\Omega,\qquad J_i^*=J\cap N_i^*\quad(i<\omega).
\tag{7.1}
$$

**证明。** 先在 K 内构造两两不交的 J-正集
(S_{\alpha,n}:α<Ω,n<ω)。以下是所需的 Ulam 分割论证。
对每个 β<Ω 取单射 u_β∶β→ω，令

$$
A_n^\xi=\{\beta>\xi:u_\beta(\xi)=n\}.
$$

对每个 ξ，(A_n^ξ)_n 的并包含一个尾段，故由 J 的可数完备性，某个 A_n^ξ 为正。
取最小这样的 n。由于 Ω 正则，某个固定 n 对 Ω 多个 ξ 适用；这些 A_n^ξ 两两不交。
重新用 Ω×ω 编号即可。

现在递归构造迭代。每到阶段 α<Ω，枚举全部行的正集为 (B_{α,n}:n<ω)，并保存其行号。
若阶段 β 的当前临界点 κ_β 属于 S_{α,n}，且 α≤β，就要求 U_β 包含
j_{αβ}(B_{α,n})；没有此任务时任取允许的正规超滤子。
每步至多一个任务，由引理 7.1 可以完成。
在 K 中使用条件理论的可定义树极大分支模式，取得整个 Ω 长运行；
节点保存枚举和已作的选择，不要求一个类全局良序。
可迭代性保证所有阶段合法。

临界点组成 Ω 中的 club

$$
C=\{\kappa_\beta:\beta<\Omega\}.
$$

严格递增、极限连续及每个早期阶段可数，给出 j(κ)＝Ω。

若 E∈J_i^*，直接极限生成性给出 α 和 E_α∈J_i^α，使 E＝j_{αΩ}(E_α)。
此后所有超滤子都排除其像；种子判据给出 κ_β∉E（β≥α）。
所以 E 避开 C 的尾段，是非平稳集。正规真理想包含非平稳理想，故 E∈J。

反过来，若 E∈𝒫(Ω)^{N_i^*}∖J_i^*，把 E 及其正性一起回拉到某个阶段，
得到 E＝j_{αΩ}(B_{α,n})。对所有足够晚的 β，若 κ_β∈S_{α,n}，调度就把
j_{αβ}(B_{α,n}) 放入 U_β。由种子判据

$$
\kappa_\beta\in j_{\beta,\beta+1}(j_{\alpha\beta}(B_{\alpha,n})),
$$

且后续映射固定 κ_β，所以 κ_β∈E。于是 E 包含 S_{α,n} 与 C 的某个尾段的交。
这个交仍为 J-正集，故 E∉J，证明 (7.1)。□

上述“正规真理想包含非平稳集”也只需其通常定义：若 C 是 club，在 κ∖C 上取
ξ↦sup(C∩ξ) 的递减函数；其纤维有界。正规性排除 κ∖C 为正。
本节没有使用博弈决定性，也没有要求 J 是超滤子的对偶极大理想。

## 8 下界的实际构造

把第 6 节得到的全部对象组成数据包

$$
d=\langle(p_i)_i,(\mathcal H_i)_i,(N_i,J_i)_i,\kappa,a\rangle.
\tag{8.1}
$$

d 遗传可数。取包含 d 的统一可数码 r。
设 (K,J) 是一个实际 Pmax 预条件，且 r∈K。
可数良基码的坍塌唯一且绝对，故 K 中的解码就是 (8.1)，并且 d∈HC^K。

K 正确地认为这一个模型序列可迭代。这里仅需向下的判断：K 中任何候选历史的
序数长度都是真实序数，相关有界定义按传递性绝对；第 5 节已经证明它的实际末模型良基。
因而 K 中每个非空候选子集都有极小元。没有使用从 K 的可迭代性判断向外提升的原则。

在 K 内应用引理 7.2，得到同时迭代 j，置

$$
b=j(a),\qquad q=(K,J,b).
\tag{8.2}
$$

对每个 i，搬运历史得到

$$
j(\mathcal H_i):(M_i,I_i)\longrightarrow(N_i^*,J_i^*),
\qquad
a_i\longmapsto b,
\qquad
J_i^*=J\cap N_i^*.
\tag{8.3}
$$

这里的历史属于 K，且它的源仍是 M_i，因为旧 HC 被固定。
其真实性也可直接由 K 的传递性读取，或应用引理 4.2。
由数据包的选择，p_i∈HC^K。

还必须验证 q 的历史参数条款，不能只验证理想等式。
取 p₀ 在 (1.1) 中的见证实数 x。
历史 (8.3) 的初等性给出

$$
N_0^*\models\omega_1=\omega_1^{L[b,x]},\qquad
\omega_1^{N_0^*}=\Omega=\omega_1^K.
\tag{8.4}
$$

对每个 ξ<Ω，N₀* 中存在 L[b,x] 的一个 ω→ξ 满射。
N₀* 与 K 传递且有同一参数 b、x，相对可构造层在共有序数上相同，
因此这些见证仍属于 K 的 L[b,x]。
另一方面，K 的 L[b,x] 不可能含 ω→Ω 满射，因为 Ω 在 K 中不可数。
故 K 满足 ω₁＝ω₁^{L[b,x]}。

q 的其余条件条款来自预条件 (K,J)，所以 q∈Pmax。
(8.3) 逐项验证 q<p_i，完成严格下降链的下界构造。

一般的非增链若最终常值，该值即为下界。否则，每一下标之后都能找到一个与当前值不同的条件码。
这个条件码的首次出现也在当前下标之后。若它更早出现，两段加强的传递性就会使这个条件严格加强自身。
用分离取得首次出现下标的集合。它在 ω 中共尾且至多可数，故有实际严格递增的 ω 共尾枚举。
把该枚举与原函数图复合，得到实际严格下降子链。原链的每项都在某个子链条件之前，故子链下界也是原链下界。

## 9 存在性输入的实例与结论

本段精确需要的上游存在性结论是：

> 对指定的一个实数 r，存在包含 r 的实际 Pmax 预条件。

对“所有下降链均有下界”的结论，只需该陈述对所有实数成立。
不需要在这个输入中预先要求模型序列可迭代、目标理想已对齐或下界已存在。

这不是空设的性质。在 L(ℝ) 满足 AD 时，标准的条件存在定理
[H，定理 4.12](https://paulblarson.github.io/pmhand.pdf#page=27)
给出对任意 A⊆ℝ、A∈L(ℝ) 的 A-可迭代条件，并使
(HC^K,∈,A∩K)≺(HC,∈,A)。
取 A＝{r}，由“存在一个属于 A 的实数”的初等性立即得到 r∈K。
本段只消费这个具体后果，不消费整个 A-可迭代性。
仓库在良基 ZFC 背景下用已有的大基数准备定理兑现同一个单实数输入。对真实下降链取任一原条件，
以单元素谓词 {r} 加强它。准备定理在根处给出的 HC 初等性把 r 收进新条件，所以可以在该条件内运行第 7—8 节。
这个实例使用下方共尾 Woodin 序列与上方可测基数。

AD 还直接给出本段所需的 ACω(ℝ)。给定非空实数集族 (A_n)，让第一位玩家首先选择 n，
第二位玩家此后逐位写一个实数 y，以 y∈A_n 为其获胜条件，其他着法不影响收益。
第一位玩家不可能有获胜策略：对其首着 n，第二位玩家可写出任意一个 A_n 的元素。
AD 因而给出第二位玩家的获胜策略；对每个 n，让第一位玩家其余着法全为零，
由该策略读出的 y_n 就是一组选择。这里没有使用全域 DC。

由第 2—8 节得到以下两种精确表述。

**局部闭性结论。** 在 ZF＋ACω(ℝ) 中，给定 Pmax 下降链及一个包含其 (8.1) 可数码
的实际预条件，(8.2) 构造出原 Pmax 中的下界。

**主线的实际实例。** 最大性稿 §8 的条件构造可把数据包的实码加入初始壳，
产生这里所需的预条件。条件及所有可数迭代历史均由实数编码，L(ℝ) 与背景拥有同一实数域，
所以该条件也是 L(ℝ) 中的真实条件。在 L(ℝ) 满足 AD 的情形，这为每条下降链提供预条件，
故 L(ℝ) 中的 Pmax 可数闭。

这里的结论止于可数闭性。无新实数、扩张中的 AC、理想饱和性及最大性均不包含在本稿中。

## 10 前提与依赖的逐项核算

| 环节 | 实际使用 | 本段消去或没有使用的依赖 |
| --- | --- | --- |
| 规范函数的初段识别 | 相对超滤子、尾集、源内正规性、明确的序位与最小原像函数 | 整个超幂良基、背景可数完备性、泛型性 |
| 规范函数支配 | 实际完整泛型历史、临界序列、可数滤过、(1.3) | 整个模型的序数高度不变 |
| 模型序列超幂 | 共同代表池、上行中的相对真值与集合见证选择 | 假定并模型满足 ZFC、重新制造每一行自己的商 |
| 从临界点到整行良基 | 内部 HC 的有界秩、全部末端代表、原始单模型可迭代性 | 假定承载历史的上行已经良基、sharps、不可分辨元 |
| 下降链的历史相容性 | 相邻见证、整段历史搬运、旧 HC 固定 | 迭代见证唯一性、为该唯一性证明几乎不交编码 |
| 极限阶段 | 临界初段的具体并、历史解码 | 普通可数直接极限自动良基、背景 DC |
| 正规超滤子存在 | 一份可数枚举、共同上行的正规理想 | 超滤子引理、背景全域选择公理 |
| 理想对齐 | Ulam 分割、明确调度、种子判据、工作模型内的长度 Ω 构造 | 博弈决定性、理想极大性、饱和性 |
| 最终条件的参数条款 | 一条搬运历史的初等性、相对 L 的初段一致性 | 一般 Π¹₂ 正确性定理 |
| 任意链的可数打包 | ACω(ℝ)；有给定统一码时不再选择 | 背景全域 AC 与全域 DC |
| 包含数据包的预条件 | 对实际实数 r 的条件存在定理实例 | 把序列可迭代性或下界存在隐藏进输入 |

MAω₁ 仍是所选标准 Pmax 条件定义中的要求，并由预条件提供。
本稿没有把它从 Pmax 定义中删去；只是闭性推导没有调用它的几乎不交编码后果。
因此不能据此宣称上游构造含 MAω₁ 的预条件也已经免费完成。

## 11 与现有仓库的对应

| 纸面对象 | Lean 入口 | 形式化边界 |
| --- | --- | --- |
| 共同函数池及整行成员截面 | [MemberRows](../YesMetaZFC/SetTheory/Pmax/Closure/MemberRows.lean)、[CommonTruth](../YesMetaZFC/SetTheory/Pmax/Closure/CommonTruth.lean)、[CommonLos](../YesMetaZFC/SetTheory/Pmax/Closure/CommonLos.lean) | (2.4) 及成员向下封闭已经实现。对每个固定的原生公式，在实际较晚行内形成逐点真值集和存在量词见证图。由此得到全公式 Łoś、原始商行的外延性、常值参数真值和原生理论。 |
| 规范函数与回归函数 | [CanonicalInside](../YesMetaZFC/SetTheory/Pmax/Closure/CanonicalInside.lean)、[CanonicalCut](../YesMetaZFC/SetTheory/Pmax/Closure/CanonicalCut.lean) | 在同一个 KP 加分离传递工作行中构造 (2.5)、(2.7)。若该行以 κ 为 ω 的 Hartogs 数，规范函数取值全都小于 κ。 |
| 单个规范类以下的整个初段 | [CanonicalInitial](../YesMetaZFC/SetTheory/Pmax/Closure/CanonicalInitial.lean) | 引理 2.2 已实现。正规性将所有前驱识别为旧分界点的规范类，实际塌缩图的像为原满射值域。 |
| 共尾初段及精确序型 | [CriticalInitial](../YesMetaZFC/SetTheory/Pmax/Closure/CriticalInitial.lean)、[ChainCritical](../YesMetaZFC/SetTheory/Pmax/Closure/ChainCritical.lean) | 从实际行表收集全部序数高度。给定逐行的历史结论和任一行内正集，构造含该种子的共同正规超滤子，再取得 (3.5) 的精确传递塌缩。原商的整体良基性无须作为输入。 |
| 原行内的临界长序数代表及末函数值 | [OrdinalRepresentatives](../YesMetaZFC/SetTheory/Pmax/Closure/OrdinalRepresentatives.lean)、[HistoryValues](../YesMetaZFC/SetTheory/Pmax/Closure/HistoryValues.lean) | 源内序数值函数池已构造。完整原迭代给出 $h(\delta_\xi)<\delta_{\xi+1}$ 的逐点读法。 |
| 单步泛型后继的高度界 | [SuccessorBounded](../YesMetaZFC/SetTheory/Pmax/Closure/SuccessorBounded.lean)、[SuccessorHeight](../YesMetaZFC/SetTheory/Pmax/Closure/SuccessorHeight.lean)、[WeakCollection](../YesMetaZFC/Model/Forcing/Extension/WeakCollection.lean)、[WeakOrdinals](../YesMetaZFC/Model/Forcing/Ground/WeakOrdinals.lean) | 实际源泛型扩张保持 KP 和全分离。比较关系在其中具有实际坍塌，坍塌序数是原后继的 $j(\kappa)$。弱扩张不增序数，故 $j(\kappa)$ 属于原行，得到 (1.3)。临界长函数池随实际根腿运输，因此原历史上的每一个后继可直接调用这个结论。 |
| 工作模型内可数序数列的有界性 | [CountableBound](../YesMetaZFC/SetTheory/Pmax/Closure/CountableBound.lean) | 在 KP 与候选注入集的序数选择下，结合原生自然数配对，对任意内部可数定义域上的 $\kappa$ 值函数取得严格序数界。 |
| 两套滤过与共同 club | [HistoryFiltration](../YesMetaZFC/SetTheory/Pmax/Closure/HistoryFiltration.lean)、[FiltrationClub](../YesMetaZFC/SetTheory/Pmax/Closure/FiltrationClub.lean) | 从原末腿读取递增连续的可数序数像表，从给定满射取得初段像表。在同一个工作模型内取互相捕获的索引，得到两套滤过逐行相等的实际 club。 |
| 共同 club 的临界索引、序型及严格支配 | [HistoryClub](../YesMetaZFC/SetTheory/Pmax/Closure/HistoryClub.lean)、[HistoryDominance](../YesMetaZFC/SetTheory/Pmax/Closure/HistoryDominance.lean) | 原临界点图在共同 club 上固定索引，并由原末腿的逆图识别规范序型，得到 (3.1)。结合实际后继高度界，工作模型内的 club 尾段给出 (3.4)。 |
| 实际加强的满射及支配 club 的成员性 | [CountableUnion](../YesMetaZFC/SetTheory/Pmax/Closure/CountableUnion.lean)、[StrengthDominance](../YesMetaZFC/SetTheory/Pmax/Closure/StrengthDominance.lean)、[ClubMeasure](../YesMetaZFC/SetTheory/Pmax/Closure/ClubMeasure.lean) | 在原工作模型收集逐行计数图，用其既有的序数配对构造末行序数高度的实际满射。正规有界理想包含该行内 club 的补集。因此任何避开原行理想的共同超滤子都包含支配 club。 |
| 原下降链的完整前缀 | [ChainArchive](../YesMetaZFC/SetTheory/Pmax/Closure/ChainArchive.lean)、[DescendingHistory](../YesMetaZFC/SetTheory/Pmax/Closure/DescendingHistory.lean) | 对每个固定根，(6.3) 从实际严格尾段的函数图构造。任取旧加强档案，所得极限历史都保留其模型、箭头和滤子至旧末行。极限临界像是严格低于背景第一不可数序数的高度并，末参数是原链参数的并。 |
| 较早极限行的档案与大小 | [PrefixArchive](../YesMetaZFC/SetTheory/Pmax/Closure/PrefixArchive.lean)、[DescendingHistory](../YesMetaZFC/SetTheory/Pmax/Closure/DescendingHistory.lean) | 从原下降链的函数图和相邻加强见证即可内部取任意两行的共同严格尾段。共同高度和参数分别是整条原链的高度并和参数并。(6.4) 有实际 19 元档案、原条件的内部 HC 证书，以及从较早末载体到共同高度的内部单射。(6.5) 的理想迹和两行各自的第一不可数序数也从原末腿读出。 |
| 全部极限行及共同商的临界初段 | [LimitRowTable](../YesMetaZFC/SetTheory/Pmax/Closure/LimitRowTable.lean)、[LimitRowCuts](../YesMetaZFC/SetTheory/Pmax/Closure/LimitRowCuts.lean) | 原收集与选择同时形成档案、载体、理想三列及可数传递并。对任何许可的共同正规超滤子，由各后行实际含有的旧历史重做逐阶段计数，得到行内满射和支配 club。整张极限行表已接到 (3.5)，临界初段的精确序型在背景中可数。 |
| 同时超幂的原始后继 | [SimultaneousRaw](../YesMetaZFC/SetTheory/Pmax/Closure/SimultaneousRaw.lean) | 在同一个共同商收集全部原始后继行。每个较早行恰为较晚行中相应常值类的全部成员，每行含同一个外部良基的临界初段。 |
| 原始行的实际 HC 坍塌 | [HereditaryDecode](../YesMetaZFC/SetTheory/Pmax/Closure/HereditaryDecode.lean)、[HereditaryCore](../YesMetaZFC/SetTheory/Pmax/Closure/HereditaryCore.lean) | 引理 4.1 的传递域坍塌已实现。由源行 KP、分离、良基性及实际 Hartogs 高度推出内部可数秩，再随 Łoś 搬运。外部良基的共同临界初段足以得到整份内部 HC 的共同传递坍塌。各小截面的坍塌值一致，有界公式在坍塌前后双向保持。 |
| 搬运后的档案、严格早期各行和根 | [ArchiveCount](../YesMetaZFC/SetTheory/Pmax/Closure/ArchiveCount.lean)、[ConstantSection](../YesMetaZFC/SetTheory/Pmax/Closure/ConstantSection.lean)、[SuccessorArchive](../YesMetaZFC/SetTheory/Pmax/Closure/SuccessorArchive.lean) | 直接读实际 19 项档案，在较晚源行构造严格早期各行的内部计数图。原档案的有界检查与逐行计数一同搬运，末载体的全部成员就是实际较早商行。每个严格早期载体的实际坍塌都限制自同一 HC 图。正规性把起点载体精确坍塌回原条件的载体。 |
| 早期模型、原箭头及后继滤子 | [FiniteDecode](../YesMetaZFC/SetTheory/Pmax/Closure/FiniteDecode.lean)、[ArchiveScope](../YesMetaZFC/SetTheory/Pmax/Closure/ArchiveScope.lean)、[ArchiveValues](../YesMetaZFC/SetTheory/Pmax/Closure/ArchiveValues.lean)、[ArchiveSteps](../YesMetaZFC/SetTheory/Pmax/Closure/ArchiveSteps.lean) | 从共同 HC 与临界初段构造实际有限扩张，坍塌精确保留原模型码、根临界点与理想、早期箭头与滤子。严格早期后继的原泛型性和商求值完整运输。首个后继已在实际下降链入口兑现为原条件上的普通泛型超幂，带已初等根腿的后继也有直接构造。 |
| 原始末行的覆盖及代表比较 | [ArchiveEndpoint](../YesMetaZFC/SetTheory/Pmax/Closure/ArchiveEndpoint.lean) | 从已解码的严格早期行构造到实际末行的每条末腿。末行全部元素由旧腿覆盖，末腿与早期箭头保持原交换律。任意两个末端代表在同一个早期行的相等和隶属关系决定末行中的相等和隶属关系。 |
| 全长严格前段及原始末行的初等性 | [ArchiveRestriction](../YesMetaZFC/SetTheory/Pmax/Closure/ArchiveRestriction.lean)、[ArchivePrefix](../YesMetaZFC/SetTheory/Pmax/Closure/ArchivePrefix.lean)、[ArchiveLegTable](../YesMetaZFC/SetTheory/Pmax/Closure/ArchiveLegTable.lean)、[ArchiveCone](../YesMetaZFC/SetTheory/Pmax/Closure/ArchiveCone.lean) | 切出原阶段序、模型表、箭头表与滤子表，重建共同量词界并搬运完整有界证书。已有历史归纳验证严格前段的全部内部公式码。带阶段标签的实际代表图收集全部末腿；原交换律和满覆盖使这张表成为以原始末行为锥顶的完整初等极限锥。 |
| 同一次同时超幂的良基性与共同传递坍塌 | [SimultaneousWellFounded](../YesMetaZFC/SetTheory/Pmax/Closure/SimultaneousWellFounded.lean)、[CommonSuccessor](../YesMetaZFC/SetTheory/Pmax/Closure/CommonSuccessor.lean)、[CollapsedHistory](../YesMetaZFC/SetTheory/Pmax/Closure/CollapsedHistory.lean) | 把同一个原始末行添入旧条件的普通历史，再应用该条件的可迭代性。各原始后继行都是向下封闭的子结构，并共同覆盖整个代表商，故得到一次共同传递坍塌。共同临界点的像精确等于 (3.5) 的序型。对任意一行，原末腿沿同一坍塌复合，产生到该传递后继行的实际全长普通历史。 |
| 旧共同高度与恒等种子 | [CommonConstantMap](../YesMetaZFC/SetTheory/Pmax/Closure/CommonConstantMap.lean)、[CommonSeed](../YesMetaZFC/SetTheory/Pmax/Closure/CommonSeed.lean) | 常值类经共同坍塌给出实际单射图。将任意有限组参数放进同一工作行，通过传递性和 Łoś 保持有界真值。恒等函数的类坍塌为旧共同高度，所有更小序数逐点固定。旧子集属于共同超滤子当且仅当其常值像包含旧共同高度。 |
| 旧前缀、(4.1) 与普通尾段的第一份滤子 | [CommonPrefixFixed](../YesMetaZFC/SetTheory/Pmax/Closure/CommonPrefixFixed.lean)、[CommonOldCoordinates](../YesMetaZFC/SetTheory/Pmax/Closure/CommonOldCoordinates.lean)、[CommonFirstFilter](../YesMetaZFC/SetTheory/Pmax/Closure/CommonFirstFilter.lean) | 行内实际计数和正规性固定严格早期载体、模型码、箭头与滤子。旧共同高度处由传递直接极限的唯一性识别整行和入腿；末腿的满覆盖与历史交换律给出 (4.1)。普通尾段的首个滤子精确等于共同超滤子在原行上的迹。指定任一行内正集，已有入口构造含该正集的实际共同商和采用该正集的普通历史。 |
| 第 5 节的后继闭包 | [CommonRowImages](../YesMetaZFC/SetTheory/Pmax/Closure/CommonRowImages.lean)、[CommonNextArchive](../YesMetaZFC/SetTheory/Pmax/Closure/CommonNextArchive.lean)、[CommonNextTable](../YesMetaZFC/SetTheory/Pmax/Closure/CommonNextTable.lean) | 同一共同坍塌收集实际载体、理想、历史档案和逐行初等过渡箭头。较晚行保留较早行的搬运档案、原根的 HC 证书及计数单射，理想迹保持。后继并模型等于整个商的传递像，新临界高度满足 (5.1) 且低于背景第一不可数序数。输出可再次作为同一后继定理的输入。 |
| 原始极限的临界初段与内部 HC | [LimitCriticalCut](../YesMetaZFC/SetTheory/Pmax/Closure/LimitCriticalCut.lean)、[LimitHereditary](../YesMetaZFC/SetTheory/Pmax/Closure/LimitHereditary.lean) | 从实际阶段图和临界高度图构造原始直极限。按原先逐点固定的序数代表取得 (5.2) 的完整坍塌；若各高度严格递增且低于背景第一不可数序数，可数极限的值仍可数，背景第一不可数序数处的值恰等于它。沿原始极限锥的一条实际初等腿搬运内部秩断言，再将整份内部 HC 一次坍塌。 |
| 极限处逐行的普通历史与真实坍塌 | [LimitCountedSection](../YesMetaZFC/SetTheory/Pmax/Closure/LimitCountedSection.lean)、[LimitArchive](../YesMetaZFC/SetTheory/Pmax/Closure/LimitArchive.lean)、[LimitPairRows](../YesMetaZFC/SetTheory/Pmax/Closure/LimitPairRows.lean)、[LimitPairedArchive](../YesMetaZFC/SetTheory/Pmax/Closure/LimitPairedArchive.lean) | 计数图和自然数的精确回读识别原根载体。较晚原始极限中搬运的档案解码为完整普通历史和原始末腿。由阶段行表和共同过渡图构造双行比较，将较早原始直极限识别为较晚极限中的实际成员截面。原条件的可迭代性证明该行良基，沿同一坍塌得到传递末行以及根腿上临界点、参数和理想的实际像。 |
| 第 5 节的极限行表 | [LimitConeAgreement](../YesMetaZFC/SetTheory/Pmax/Closure/LimitConeAgreement.lean)、[LimitRowTransport](../YesMetaZFC/SetTheory/Pmax/Closure/LimitRowTransport.lean)、[LimitConeTable](../YesMetaZFC/SetTheory/Pmax/Closure/LimitConeTable.lean)、[SimultaneousLimit](../YesMetaZFC/SetTheory/Pmax/Closure/SimultaneousLimit.lean) | 两份传递极限的比较在早行上逐点为恒等，晚行极限腿把原早载体送到实际早极限。原档案码、根条件的 HC 覆盖、计数注入和理想迹沿同一条晚行极限腿运输。背景内收集所有传递极限和档案。临界高度取旧高度的上确界，参数取旧参数的并。可数阶段取得载体并的计数图，在背景第一不可数末端得到同样的行表数据和精确末高度。 |
| 极限的实际共同箭头 | [CommonLimitLegs](../YesMetaZFC/SetTheory/Pmax/Closure/CommonLimitLegs.lean) | 从各行极限腿的实际图并收集整个旧阶段到新极限的单射。每行的初等腿是对应共同箭头的精确限制。共同箭头运输载体、高度、参数和理想并与旧箭头复合，所有旧阶段的像覆盖整个极限载体并。 |
| 同时阶段史的实际延长 | [StageAppend](../YesMetaZFC/SetTheory/Pmax/Closure/StageAppend.lean)、[StageRun](../YesMetaZFC/SetTheory/Pmax/Closure/StageRun.lean)、[StageSuccessorAppend](../YesMetaZFC/SetTheory/Pmax/Closure/StageSuccessorAppend.lean) | 给定新阶段的实际入腿和行表，一次追加全部模型码、逐列初等箭头、共同箭头、高度和参数。所有旧坐标逐项保持，后继和可数极限的输出满足同一个运行接口。后继可采用指定正集并返回对应共同箭头的精确种子判据。 |
| 原下降链进入实际前段列 | [StageFrameSuccessor](../YesMetaZFC/SetTheory/Pmax/Closure/StageFrameSuccessor.lean)、[StageFrameUnion](../YesMetaZFC/SetTheory/Pmax/Closure/StageFrameUnion.lean)、[StageFrameStep](../YesMetaZFC/SetTheory/Pmax/Closure/StageFrameStep.lean) | 从原下降链构造零阶段及其实际前段码。给定共尾相容前段的实际函数，逐图取并保留每份前段和整份运行的不变量。后继与可数极限可把新状态作为一项写入同一张前段列，并保持旧码的精确函数图。 |
| 全长可定义递归与实际 Ulam 调度 | [StageRowSyntax](../YesMetaZFC/SetTheory/Pmax/Closure/StageRowSyntax.lean)、[StageRunSyntax](../YesMetaZFC/SetTheory/Pmax/Closure/StageRunSyntax.lean)、[BranchRecursion](../YesMetaZFC/SetTheory/Pmax/Hull/BranchRecursion.lean)、[ScheduledStageTape](../YesMetaZFC/SetTheory/Pmax/Closure/ScheduledStageTape.lean) | 阶段合法性和保留关系已有完整一阶检验。在 KP 中，类树分支模式从可定义的逐步延长得到实际递归，也为能单射进 Ω 的指标集收集实际见证。运行保存旧枚举、到期任务与后继滤子。 |
| 单实数编码与预条件内的初始行表 | [InitialRowCode](../YesMetaZFC/SetTheory/Pmax/Closure/InitialRowCode.lean)、[InitialRowNative](../YesMetaZFC/SetTheory/Pmax/Closure/InitialRowNative.lean) | 所选档案逐项属于实际晚行，故可连同原链、载体、理想和计数图打包为一个实数。传递 KP 模型用全分离解码并识别同一根。任何含此实数的实际条件都取得准确的内部行表、低于自身第一不可数序数的初始高度，以及各原条件的内部遗传可数证书。 |
| 实际条件内的零阶段 | [StageFormulaCodes](../YesMetaZFC/SetTheory/Pmax/Closure/StageFormulaCodes.lean)、[StageRoot](../YesMetaZFC/SetTheory/Pmax/Closure/StageRoot.lean)、[InitialStageNative](../YesMetaZFC/SetTheory/Pmax/Closure/InitialStageNative.lean) | 从条件自身的 κ 幂集恢复公式指令图的幂集，用全分离收齐内部有限公式码。从原档案的有界函数检验恢复每行的高度和参数，构造逐行初等恒等图及共同恒等图。枚举覆盖整个载体并，零阶段值保留原初始行表六个坐标。 |
| 实际预条件中的 Ulam 调度 | [UlamMatrix](../YesMetaZFC/SetTheory/Pmax/Condition/UlamMatrix.lean)、[ConditionNative](../YesMetaZFC/SetTheory/Pmax/Condition/ConditionNative.lean) | 两次使用条件自身的正规理想，再用弱条件中的序数有界性重编号。调度图属于预条件，每一片在其理想下为正，亦在其内部平稳。 |
| 实际条件内第一个同时后继的行表 | [InitialStageNative](../YesMetaZFC/SetTheory/Pmax/Closure/InitialStageNative.lean)、[StageTapeSchedule](../YesMetaZFC/SetTheory/Pmax/Closure/StageTapeSchedule.lean)、[NativeCommonModel](../YesMetaZFC/SetTheory/Pmax/Closure/NativeCommonModel.lean)、[NativeNextArchive](../YesMetaZFC/SetTheory/Pmax/Closure/NativeNextArchive.lean) | 读取原零阶段递归图和实际 Ulam 表，选出唯一到期正集或默认临界点。行理想沿同一成员模型的满同构恢复，共同正规超滤子包含到期任务。KP 构造原共同商，背景的原条件可迭代性验证同一商的良基性，工作条件实际坍塌该商。新临界高度在条件内可数，共同箭头逐点固定旧临界点以下并保留精确测度迹。载体列与理想列由共同箭头复合原列，原档案的有界检验支持在同一条件内收集整份后继档案列。 |
| 实际后继的完整初等入腿 | [NativeTruth](../YesMetaZFC/SetTheory/Pmax/Closure/NativeTruth.lean)、[NativeNextLegs](../YesMetaZFC/SetTheory/Pmax/Closure/NativeNextLegs.lean) | 用条件已有的 κ 幂集恢复可数行的完整赋值空间。全分离和类树分支给出实际真值表。比较全部内部有限程序时，沿行号归纳，量词见证由载体成员满性回拉并在条件内更新赋值。背景初等性由此回收到每个原共同箭头的实际限制，再由内部统一化收集整列 `Smap_d`。 |
| 任意前段的祖先入腿 | [SuccessorLegs](../YesMetaZFC/SetTheory/Pmax/Closure/SuccessorLegs.lean)、[NativeSuccessorLegs](../YesMetaZFC/SetTheory/Pmax/Closure/NativeSuccessorLegs.lean) | 旧箭头列的值域给出统一坐标界，KP 的有界分离和图收集构造所有祖先到新末端的复合图。完整初等性经实际中间赋值传递。逐行复合图精确等于共同入腿在相应行上的限制，并随同运输载体、临界高度与参数。 |
| 任意后继写入原递归 | [NativeStageAppend](../YesMetaZFC/SetTheory/Pmax/Closure/NativeStageAppend.lean)、[NativeSuccessorTape](../YesMetaZFC/SetTheory/Pmax/Closure/NativeSuccessorTape.lean)、[NativeConditionSuccessor](../YesMetaZFC/SetTheory/Pmax/Closure/NativeConditionSuccessor.lean) | 末值所存的原档案经成员满嵌入恢复背景行表，从实际 Ulam 调度选种子，完成同一共同商的坍塌并追加所有模型与箭头。新运行精确保留旧序、模型码、箭头、高度和参数。用新载体并的实际枚举与原滤子生成 `Cl_tape_next_d` 的后继值，延长同一递归图，其在新坐标前的限制等于原图。零阶段入口也调用此定理。 |
| 条件内的可数极限逐列构造 | [NativeLimitPrefix](../YesMetaZFC/SetTheory/Pmax/Closure/NativeLimitPrefix.lean)、[NativeRunImage](../YesMetaZFC/SetTheory/Pmax/Closure/NativeRunImage.lean)、[NativeLimitImage](../YesMetaZFC/SetTheory/Pmax/Closure/NativeLimitImage.lean)、[NativeLimitTable](../YesMetaZFC/SetTheory/Pmax/Closure/NativeLimitTable.lean) | 对原递归的相容前段逐图取并，旧坐标保留各自原阶段证书。KP 构造每列的带标号域、规范商与关系图。原图在背景中仍满足同一定向系统和商关系，背景传递极限锥的满覆盖将原商的坍塌目标和全部腿图逐值确定。工作条件在同一商上作坍塌，构造内部计数图和完整初等腿，再把全部传递模型及其腿收进一张实际表。 |
| 条件内的极限共同入腿与写回 | [NativeLimitLegs](../YesMetaZFC/SetTheory/Pmax/Closure/NativeLimitLegs.lean)、[NativeLimitRows](../YesMetaZFC/SetTheory/Pmax/Closure/NativeLimitRows.lean)、[NativeLimitTape](../YesMetaZFC/SetTheory/Pmax/Closure/NativeLimitTape.lean) | 从实际逐列腿表形成共同入腿。背景对同一张表验证载体与理想的运输、精确限制和与旧箭头的复合。条件内部收集理想列、晚行中的普通档案和整个载体并的计数图。极限高度是旧高度的并，参数是旧参数的并。写入极限值后，在新坐标前的限制等于原递归。 |
| 条件内的全长递归和临界点俱乐部 | [NativeScheduledTape](../YesMetaZFC/SetTheory/Pmax/Closure/NativeScheduledTape.lean)、[NativeScheduledRun](../YesMetaZFC/SetTheory/Pmax/Closure/NativeScheduledRun.lean) | 零、后继和可数极限均满足同一个内部公式，条件自己的类树分支模式产生直到其第一不可数序数的运行。从原链的实码取得同一条件中的 Ulam 调度、全长递归及阶段图。临界点列严格递增且连续，其实际值域是条件内部俱乐部。 |
| 条件自身第一不可数末端及原理想迹 | [NativeTerminal](../YesMetaZFC/SetTheory/Pmax/Closure/NativeTerminal.lean)、[NativeTerminalTrace](../YesMetaZFC/SetTheory/Pmax/Closure/NativeTerminalTrace.lean) | 以条件自身的 κ 配对图编号并用已有的 P(κ) 构造赋值空间。在原运行上取得每列传递极限、共同入腿、末理想列和普通历史。临界点俱乐部的尾段与各后继种子判据逐行证明末理想恰等于原理想在该行的迹。 |
| 原下降链的实际下界 | [NativeTerminalParameter](../YesMetaZFC/SetTheory/Pmax/Closure/NativeTerminalParameter.lean)、[DescendingLowerBound](../YesMetaZFC/SetTheory/Pmax/Closure/DescendingLowerBound.lean)、[DescendingLowerBoundLR](../YesMetaZFC/SetTheory/Pmax/Closure/DescendingLowerBoundLR.lean) | 末参数在同一条件内满足相对构造判据，原载体和原理想配上该参数构成实际下界。已有 LR 准备加强在良基 ZFC 大基数背景中把链的实码收进工作条件。任意实际严格下降链与任意实际非增链均有下界。 |
| 第一不可数末端及 NS 迹 | [ScheduledTapeEndpoint](../YesMetaZFC/SetTheory/Pmax/Closure/ScheduledTapeEndpoint.lean)、[ScheduledTapeSeedRead](../YesMetaZFC/SetTheory/Pmax/Closure/ScheduledTapeSeedRead.lean)、[ScheduledTapeTerminalNS](../YesMetaZFC/SetTheory/Pmax/Closure/ScheduledTapeTerminalNS.lean) | 同一份实际运行的末高度为背景第一不可数序数。临界点图的值域闭无界。零集避开此俱乐部的尾段，末行内的正集含一个 Ulam 平稳片与该尾段的交，故末理想等于背景非平稳理想的逐行限制。证明也适用于对相同调度为正的任一正规有界真理想。 |
| 原下降链的加强见证与相对构造参数 | [ScheduledChainLimit](../YesMetaZFC/SetTheory/Pmax/Closure/ScheduledChainLimit.lean) | 末行并实际包含每个原条件的遗传可数证书、普通迭代末箭头及末行。同一个原见证实数满足背景模型对末参数的相对构造判据。 |
| 含指定正集的共同正规超滤子 | [UnionIdeal](../YesMetaZFC/SetTheory/Pmax/Closure/UnionIdeal.lean)、[CommonRun](../YesMetaZFC/SetTheory/Pmax/Closure/CommonRun.lean)、[CommonUltrafilter](../YesMetaZFC/SetTheory/Pmax/Closure/CommonUltrafilter.lean) | 已实现引理 7.1。KP 从实际相容行表形成并理想并验证逐行精确理想迹。加上全分离及载体并的实际计数图，即可构造决定性下降列及其向上闭包。每轮取枚举中的首个合法加强，同时完成布尔决定和回归函数任务。所得共同正规超滤子包含指定正集，避开整个并理想。 |

`cl_kp_cover_chain_l` 从内部递增行表取出容纳任意有限参数的实际工作行。
共同原始商使用该行表的真实并作为候选函数池，切片构造只调用单个工作行的理论。
`cl_descending_chain_aligned_l` 在满足 ZFC 的良基工作模型内，从实际严格下降链得到第 7 节的 NS 对齐及第 8 节的普通加强见证和相对构造参数。`cl_descending_native_run_l` 从同一原链的实码在实际条件内构造全长 Ulam 调度和临界点俱乐部。`cl_descending_lower_bound_code_l` 用这份运行的末端历史及精确理想迹，在含码条件的载体上实现第 8 节的实际下界。`cl_nonincreasing_lower_bound_lr_l` 用已有的大基数准备定理提供含码条件，并给出原非增链的下界。

在良基 ZF 中，[ConditionSet](../YesMetaZFC/SetTheory/Pmax/Condition/ConditionSet.lean) 从实际 HC 分离全部条件和反身加强图。类树以原程序定义的实际三份关系图呈示。KP 的有界收集通过传递容器表达。正向将原公式的量词限制在容器中，对容器应用有界收集。反向用传递容器之间的 Δ₀ 绝对性将局部见证送回条件，所得容器的并就是原公式的收集界。

[ForcingOrder](../YesMetaZFC/SetTheory/Pmax/Closure/ForcingOrder.lean) 将这套实际呈示接入力迫框架。在上述良基 ZFC 大基数背景下，同一个偏序内部可数闭且可数分配。普通泛型扩张中的实数来自旧实数的规范名称。

[IterabilityAbsolute](../YesMetaZFC/SetTheory/Pmax/Condition/IterabilityAbsolute.lean) 接通 L(ℝ) 与母背景对同一可数根的普通可迭代性比较。若 Ω 末行不良基，先将下降列沿原极限入腿拉回严格早期的行，再限制原四张历史表。固定根后重编号的历史及下降列都在共同 HC 中。对后继和初等证书作一次固定这些参数的可数传递坍塌，完整的有界检验保持成立，L(ℝ) 因而能用自己的 ZF 读回坏历史。

[OrderAbsolute](../YesMetaZFC/SetTheory/Pmax/Condition/OrderAbsolute.lean) 对两侧均为条件的同一对原码证明严格加强等价。根与末端参数由原码和有界高度检验确定。向内把原上方条件所含的规范档案逐列拉回，再恢复实际后继、极限和末端理想迹。

[ConditionAbsolute](../YesMetaZFC/SetTheory/Pmax/Condition/ConditionAbsolute.lean) 由共同 HC 恢复原载体、成员图和计数单射。在同一原成员结构内核验 KP、ZFC°、MA、原理想及相对构造见证，再接到可迭代性。[ForcingOrderLR](../YesMetaZFC/SetTheory/Pmax/Closure/ForcingOrderLR.lean) 逐成员识别整个条件集与加强图。任意内层下降链送到母背景后，其下界从同一个载体回收。稠密开族的逐行条件只读共同载体，也随同一包含运输，所以 L(ℝ) 的分配性和无新实数结论无需额外使用其内部选择。

[ExtensionHC](../YesMetaZFC/SetTheory/Pmax/Closure/ExtensionHC.lean) 在同一实际名称商中得到原泛型的集合值及整个 HC 的双向识别。旧值 ω 序列由分配性回收，任何可数的 Ω 子集也有实际旧原像。由母背景中原像的界推出扩张中的 Ω 正则。[DenseHeight](../YesMetaZFC/SetTheory/Pmax/Closure/DenseHeight.lean) 把指定序数的实码和内部计数图送入实际严格加强，再从 L(ℝ) 的偏序中分离出每个高度需求的稠密集。实际泛型在每个已有条件之下都命中该需求。

## 文献

- [L] Paul B. Larson，
  [An introduction to Pmax forcing](https://www.math.cmu.edu/~eschimme/Appalachian/LarsonNotes.pdf)，
  2009 年讲义稿，后发表于 2012 年的 Appalachian Set Theory。
  本文跟随其规范函数路线，但展开原始商初段、历史解码及下降链见证的构造。
- [H] Paul B. Larson，
  [Forcing over models of determinacy](https://paulblarson.github.io/pmhand.pdf)，
  Handbook of Set Theory 章节的作者稿。第 1 节固定条件理论，第 3 节处理模型序列，
  定理 4.12 提供本文最后所需的实际预条件。
- [S] Paul B. Larson、Chris Lambie-Hanson，
  [Strongly increasing sequences，v4](https://arxiv.org/html/2503.06758v4)，2026。
  第 3 节说明同一模型序列方法在 Pmax 变体中的使用；本文没有采用其额外序列参数或修改原偏序。

本文的依赖重组不主张新的集合论独立性或一致性结果。
