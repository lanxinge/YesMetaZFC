# 把证明系统自己的检验能力单独拿出来

[本轮导读](Capacity.zh.md) · [算术轮数定理与编码约定](Arithmetic.zh.md) · [有限表与一致性迭代](Progressions.zh.md)

## 1　同一批数码实例，三种不同的准入条件

沿用[算术篇](Arithmetic.zh.md)的可靠、可枚举的 $S\supseteq\mathrm{PA}$，原始递归检查 $\mathrm{Check}_S$ 和 $S_j=S+\mathrm{True}\,\Pi^0_j$。$\Box_S\theta$ 表示存在一份 $S$ 证明。$\Box_{S_j}$ 用该文 (3) 的有限真公理表表示，检验这张表可以需要非可计算的真值信息。以 $\mathrm{Cn}$ 默认为每行的普通闭包。

一次合并欲推出 $\gamma\to\forall x\,\varphi(x)$。$\mathrm{qr}(\gamma)\le g$，$\mathrm{qr}(\varphi)\le q$。记 $\psi(x)=(\gamma\to\varphi(x))$。多变量可配对为一元。比较三种前提。

1. **逐项有证明**。每个实际自然数 $n$ 都有 $S\vdash\psi(\bar n)$。这是 $A_1(q,g)$。
2. **底层理论证明整批可证**。要求 $S\vdash\forall x\,\Box_S\psi(\dot x)$。
3. **底层理论验证一个给出证明的程序**。要求有原始递归 $f$，使 $S\vdash\forall x\,\mathrm{Check}_S(f(x),\ulcorner\psi(\dot x)\urcorner)$。

第三种比第二种对单个输入要求更多数据。以下计算的是把**所有合格结论加入后闭合**所得到的理论。记第二种和第三种对应的结果分别为 $V$ 和 $V^{\rm pr}$。

记 $\operatorname{Rfn}_{\le g}(B)$ 是所有 $\Box_B\theta\to\theta$，其中 $\theta$ 为秩不超过 $g$ 的闭句。$\operatorname{RFN}_{\le q}(S)$ 则是所有 $\forall x(\Box_S\varphi(\dot x)\to\varphi(x))$，其中 $\mathrm{qr}(\varphi)\le q$。分别称为局部反射和统一反射。$\infty$ 表示不限秩。

**定理。** 对有限 $q$，条件上限 $g\ge q$ 可无界，

$$\begin{aligned}
V^{\rm pr}(q,g)=V(q,g)
 &=\mathrm{Cn}\big(S+\operatorname{Rfn}_{\le g}(S_q)\big),\\
A_1(q,g)
 &=\mathrm{Cn}\big(V(q,g)+\mathrm{True}\,\Pi^0_{\min(2,q+1)}\big).
\end{aligned}\tag{1}$$

特别地，

$$
V(q,q)=\mathrm{Cn}(S+\mathrm{Con}(S_q))
      =\mathrm{Cn}(S+\operatorname{RFN}_{\le q}(S)).
\tag{2}
$$

完全无界时，

$$
V^{\rm pr}(\infty,\infty)=V(\infty,\infty)=\mathrm{Cn}(S+\operatorname{RFN}(S)),\qquad
A_1(\infty,\infty)=\mathrm{Cn}(V(\infty,\infty)+\mathrm{True}\,\Pi^0_2).
\tag{3}
$$

下表的两行都只用无量词矩阵。

| 条件上限 | 程序经理论验证 | 逐项有证明 |
|---|---|---|
| $g=0$ | $S+\mathrm{Con}(S)$ | $S+\mathrm{True}\,\Pi^0_1$ |
| $g=\infty$ | $S+\operatorname{Rfn}(S)$ | $S+\mathrm{True}\,\Pi^0_1$ |

同一次放开闭假设，对两种准入条件有不同影响。

## 2　为何验证过的程序已经达到反射的上界

**从检验到一致性。** 回忆[算术篇式 (4)](Arithmetic.zh.md)。要证明 $\gamma\to\mathrm{Con}(S_q+\gamma)$，用的矩阵是

$$
\neg\left(
H_q(s)\land\mathrm{Check}_S(p,
\ulcorner H_q(\dot s)\to(\gamma\to\bot)\urcorner)
\right).
\tag{4}
$$

$q=0$ 时省去表，直接检查 $p$ 是否证明 $\gamma\to\bot$。式 (4) 的每个具名实例在条件 $\gamma$ 下都有一份**统一生成**的普通证明。

- 检查成功时，复制 $p$，附上命题逻辑推理。用其结论排除 $\gamma\land H_q(\bar s)$。
- 检查失败时，直接把原始递归的否定检验算式写成数码计算证明，附上命题推理。

对固定原始递归测试的每一步，证明生成器由初始函数、复合、原始递归的定义方程及等号替换构成。递归情形沿计算次序接上此前生成的证明。程序原始递归，PA 对这段递归归纳，证明输出确实通过证明检查。固定公式的代入与项值转数码也用同一操作。这没有判定 $H_q(s)$ 的真假。

所以第三种准入已经能加入全部 $\gamma\to\mathrm{Con}(S_q+\gamma)$。用固定的证明变换，这些正是 $\Box_{S_q}\neg\gamma\to\neg\gamma$。对任意秩 $\le g$ 的 $\theta$ 取 $\gamma=\neg\theta$ 即得 (1) 第一行的下界。

**反方向。** 对每个固定秩至多 $q$ 的矩阵，PA 证明

$$
\neg\varphi(x)\to\Box_{S_q}\neg\varphi(\dot x).
\tag{5}
$$

对 $q=0$ 是原始递归计算。对正 $q$，将否定写成有限个 $\Pi^0_q$ 和 $\Sigma^0_q$ 式的布尔组合并把否定推到内部。真的 $\Pi^0_q$ 式可以直接用一项真表作证明，真的 $\Sigma^0_q$ 式可先取见证，再用 $\Pi^0_{q-1}$ 真表。固定翻译的正确性在 PA 内带参数成立，合取与析取用证明变换。这是在 PA 内构造条件式 (5)，无需每次数值地决定哪个分支为真。

若有第二种准入证据，$S$ 证明每个 $x$ 都有 $\Box_S(\gamma\to\varphi(\dot x))$。若某个 $x$ 违反矩阵，由 (5) 及证明复合得 $\Box_{S_q}\neg\gamma$。对 $\neg\gamma$ 的局部反射给出 $\neg\gamma$，所以合并结论成立。第三种蕴涵第二种是直接存在引入。至此两种闭包相等。

当 $g=q$，(5) 同样用于闭句 $\gamma$，从而仅凭 $\mathrm{Con}(S_q)$ 已有 $\gamma\to\mathrm{Con}(S_q+\gamma)$。反过来取恒真 $\gamma$ 即得一致性。

## 3　与统一反射、真句的关系

对 $\mathrm{qr}(\varphi)\le q$，改用矩阵

$$
\mathrm{Check}_S(p,\ulcorner\varphi(\dot x)\urcorner)\to\varphi(x).
\tag{6}
$$

证书成功时复制证明，失败时证明检验失败。这给出第三种准入，合并得到统一反射。反向若 $g=q$，可以直接对 $\psi=\gamma\to\varphi$ 使用统一反射，便从第二种证据推出结论。得到 (2)，不限秩时同得 (3) 的第一部分。

若只逐项有证明，则

$$ \forall x\,\Box_S\psi(\dot x) $$

是一个实际为真的 $\Pi^0_2$ 句。加入这批真句后，第 2 节的反方向证明逐字可用。反过来 $q\ge1$ 时，任意真 $\Pi^0_2$ 句都能写作 $\forall x\exists y\,R(x,y)$，其中 $R$ 可原始递归检验。每个标准 $x$ 有标准见证，故逐项可证。$q=0$ 时，[算术篇](Arithmetic.zh.md)已独立给出 $A_1(0,g)=S_1$。这证明 (1)、(3) 的第二部分。

**两层差别。** 若外部只要一台在每个标准输入上都停机的找证明程序，那么逐项有证明时枚举普通证明直至找到即可。要 $S$ 自己证实这台程序总能给出正确证明，强度就变了。令 $V$ 为任何固定预算下的验证闭包。由 (1)–(3) 可取一个有效枚举，且 $V$ 标准可靠。故 $A_1(0,0)$ 已经证明真 $\Pi^0_1$ 句 $\mathrm{Con}(V)$，而 $V$ 不能证明它。对任何给定的可靠、可有效枚举的反射进程总理论，完全相同的分离仍然有效。这是逐个给定进程的一句话，并未提供同时支配所有外部进程的一个有效系统。

## 4　与先例的界线

- [Schmerl，Iterated reflection principles and the ω-rule](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/iterated-reflection-principles-and-the-rule/F1B1F9BB834AAA08C4C2BB1257CED304) 讨论了迭代反射与 $\omega$ 规则的关系。[Beklemishev 第 2 节](https://www.phil.uu.nl/ozsl/articles/beklemishev03.pdf) 给出局部、统一反射及与带真句的一致性之间的经典联系。
- [Gadsby，Properties of Selector Proofs，例 3.4–3.5](https://arxiv.org/pdf/2509.19373#page=7) 将 (6) 的核心构造追溯到 Feferman，并记录了 Artemov 的逐项一致性检验。该文命题 4.4 说明，不能一般地用某个理论对全称句的可证性反推出**该特定矩阵**有选择证明。本文计算合并后再经普通推理的闭包，未作这种反推。其命题 4.10 关于限制到固定有限公理片段的结果也值得对读。
- 仓库的 [PureLoeb](../../../YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean#L39) 已在相应对象理论内处理一种 Löb 推理。本篇改用算术的数码、真公理表和指定证明谓词。不能把那份形式化直接认作本篇证明。

本节把秩受限的闭条件和矩阵分开计价。经典的反射原理、逐项一致性证明和可导性条件均有先例。这里没有作优先权断言。
