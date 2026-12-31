# 从干预区域判断类选择

**核心问题。** 固定一个读表，每次只改一个控制位。记下这次改动会让哪些位置改读另一边。能否只看这张表，就知道把所有能稳定读取的类合在一起以后，还能否做完整类选择？

以下给出一条纸面判准。表格和组合条件都可以在原地模型计算。类域等式与失败见证独立于正向选择论证，完整类选择的充分性引用[非平稳支撑稿定理 B](NonstationarySupports.tex)。这是固定相干树上的一族模型，未主张所有读表都具有下述形式。

## 1　只给出每次干预的作用范围

在[原有设置](TailSupports.zh.md)中给定旧集合列 $(A_\nu:\nu<\kappa)$，其中 $A_\nu\subseteq\kappa$。要求每个位置 $\xi$ 只属于少于 $\kappa$ 个 $A_\nu$。例如 $A_\nu$ 可以是一个尾段、一整行、半行，或彼此交叠的许多这样的区域。把树的输入按旧双射分为控制位 $a_\nu$ 和两列数据 $b_{\xi,0},b_{\xi,1}$。

令 $L_\xi=\{\nu:\xi\in A_\nu\}$。在地模型为每个 $\xi$ 取足够高的一个树节点，在 $L_\xi$ 对应的控制坐标上得到参考值 $r_\xi$。计算

$$
 s_\xi=|\{\nu\in L_\xi:a_\nu\ne r_\xi(\nu)\}|\pmod 2,\qquad
 u_\xi=b_{\xi,s_\xi},\qquad v_\xi=b_{\xi,1-s_\xi}.
$$

相干性保证差集有限。故单独翻动 $a_\nu$ 恰好在 $A_\nu$ 上交换 $u,v$，其余位置不变。初始观察者是 $\mathcal N=\mathcal D(a,u)$。

稳定的定义沿用[换边实验](SwitchingRows.zh.md)。一个单生成类域有某种表示，使足够远的任意有限翻转仍生成同一个类域。定义 $\mathcal L$ 为 $\mathcal N$ 内所有稳定单生成类域的并，$\mathcal H$ 为所有包含 $\mathcal N$ 的稳定单生成类域的交。

先固定控制列，进入 $V[a]$。数据重排后仍由同类的相干树给出，证明见[逐行实验第 1 节](StableRows.zh.md)。在这个背景中写

$$
 I_\delta=\{R\subseteq\kappa:\forall\nu\ge\delta,\ R\cap A_\nu\text{ 有界}\},
 \qquad J=\bigcup_{\delta<\kappa} I_\delta .
$$

$J$ 对少于 $\kappa$ 项的并封闭。记 $J^\perp$ 为与 $J$ 每个成员的交都有界的集合族。

## 2　上下两侧都能算出

$$
 \boxed{\displaystyle
 \mathcal L=\bigcup_{R\in J}\mathcal D(a,u\upharpoonright R),\qquad
 \mathcal H=\bigcup_{S\in J^\perp}\mathcal D(a,u,v\upharpoonright S).}
 \tag{1}
$$

**一个旧覆盖。** 每个 $R\in I_\delta$ 都包含在某个原地模型 $V$ 的 $K\in I_\delta$ 中。取控制树上的实际条件 $p$ 迫使 $\dot R\in I_\delta$。令 $K$ 为所有在 $p$ 下可能进入 $\dot R$ 的位置之集。对每个 $\nu\ge\delta$，链条件在 $p$ 下统一界住 $\dot R\cap A_\nu$，故也界住 $K\cap A_\nu$。

**下侧。** 若稳定的 $\mathcal D(w)$ 包含在 $\mathcal N$ 中，取实际条件迫使 $w$ 由 $(a,u)$ 和旧参数定义。对每个足够晚的 $\nu$ 翻控制位。稳定性保证 $\mathcal D(w)$ 也包含在交换 $A_\nu$ 后的类域中。在 $V[a]$ 中将原读数和全部这些修改读数取交，由[坐标交公式](TailSupports.zh.md)得到某个 $I_\delta$ 的支撑界。反过来，对每个旧 $K\in I_\delta$，读表 $(a,u\upharpoonright K)$ 在足够远的有限翻转下只改变有界多个输出。用旧覆盖即可得到全部 $R\in J$。

**上侧。** 对每个这样的旧 $K$，在 $K$ 上只读已选列，在外面按原左右次序读两位，始终记录 $a$。这是稳定上界，等同于 $\mathcal D(a,u,v\upharpoonright(\kappa\setminus K))$。对这些上界取交，旧覆盖和坐标交公式给出 (1) 右式。

反过来，给一个任意的稳定单生成上界。取迫使 $(a,u)$ 从其生成元读出的实际条件，逐一翻动足够晚的控制位。于是除 $a,u$ 外，该上界还读到每个 $\nu\ge\delta$ 的 $v\upharpoonright A_\nu$。

若 $S\in J^\perp$，则 $S$ 模有界地包含于少于 $\kappa$ 个 $\nu\ge\delta$ 的 $A_\nu$ 之并。否则对每个 $\eta<\kappa$ 从 $S$ 选一点，避开此前已选各点的有界初段，也避开 $\delta\le\nu<\eta$ 的全部 $A_\nu$。得到 $I_\delta$ 中的无界子集，矛盾。单生成上界可聚合少于 $\kappa$ 个读数，因为它是某个外部子扩张的完整类域，且全扩张不加短的旧码序列，见[布尔表达式论证](TailSupports.zh.md)。于是它含 $v\upharpoonright S$，完成证明。

上面构造的旧 $K$ 所对应的下界、上界都满足有界输出变化。因此若筛选时只准[固定分块](BlockReadings.zh.md)，两个答案仍然相同。

## 3　完整类选择等价于反复覆盖

写 $X\subseteq^*Y$ 表示 $X\setminus Y$ 有界。在上述例子中以下条件等价。

1. $\mathcal L$ 满足完整类选择。
2. $\mathcal L$ 满足允许整个前史的全序数依赖类选择。
3. $J=I_\delta$ 对某个 $\delta<\kappa$ 成立。
4. 存在 $\delta<\kappa$，使任意 $\nu\ge\delta$ 和任意更晚的起点 $\eta$ 都满足

$$
  \exists D\subseteq\kappa\setminus\eta\quad
     |D|<\kappa\quad\text{且}\quad
     A_\nu\subseteq^*\bigcup_{\rho\in D} A_\rho .
 \tag{2}
$$

**组合部分。** $J=I_\delta$ 等价于对每个 $\nu\ge\delta$ 都有 $A_\nu\in J^\perp$。由第 2 节的逐点避开论证，这正是 (2)。反向也可直接取 $R\in I_\eta$，用少于 $\kappa$ 个有界交的并界住 $R\cap A_\nu$。涉及的短指标集都是旧的，所以 (2) 在 $V$ 和 $V[a]$ 中等价。

**正向选择。** 若 $J=I_\delta$，给定其中的 $\kappa$ 个支撑 $R_i$。令

$$
 R=\bigcup_{i<\kappa}
       \left(R_i\setminus\bigcup_{\delta\le\nu\le i} A_\nu\right).
$$

每项只损失有界集。对固定 $\nu\ge\delta$，只有 $i<\nu$ 能贡献交点，故 $R\in I_\delta$。这给出[前稿定理 B](NonstationarySupports.tex)的 $D_\kappa$，因而推出两种选择。

**失败见证。** 若没有这样的 $\delta$，则有无界多个 $\nu$ 可取 $R_\nu\in J$ 使 $R_\nu\cap A_\nu$ 无界。在其他位置填空集。这一列在 $V[a]$ 中选择，逐项给出投影树。每棵树在 $\mathcal L$ 中各自有枝。若一份类码给出所有枝，它的支撑 $R\in J$ 就要模有界地包含所有 $R_\nu$，因为每棵树上的枝只差有限位。取足够晚的上述 $\nu$，则 $R\cap A_\nu$ 既有界又无界，矛盾。故完整类选择失败，依赖版也失败。少于 $\kappa$ 的历史长度都仍可行。

## 4　什么时候上下两侧真的有端点

有最大稳定单生成下界，当且仅当 $J$ 有模有界最大元，也当且仅当有最小稳定单生成上界。

下侧直接由 (1) 和单点检验得到，用旧覆盖把最大元换成旧 $K$。此时 $J^\perp$ 由 $\kappa\setminus K$ 模有界生成，上侧也取到。反向若上侧取到，(1) 中的一个生成元必落在某个 $S\in J^\perp$ 的那一项。稳定性迫使它读出所有足够晚的 $v\upharpoonright A_\nu$，所以 $A_\nu\subseteq^*S$ 最终成立。于是 $\kappa\setminus S\in J$，且模有界地包含全部 $J$ 成员，证毕。

## 5　三种可直接区分的结果

| 选择干预区域的方法 | 稳定下侧的支撑 $J$ | 有最大稳定单生成下界 | 完整类选择 |
|---|---|---|---|
| $A_\nu$ 是 $\nu$ 之后的整个尾段 | 只有有界集 | 有 | 有 |
| 把位置分成 $\kappa$ 个无界行，每行各被干预一次 | 只有有界多行可取无界部分 | 无 | 无 |
| 对每行反复干预越来越晚的尾段 | 每行都只能取有界部分 | 无 | 有 |

第三行的具体实现取无界行划分 $(B_i)$，并选每个纤维都无界的 $\ell:\kappa\to\kappa$。令 $A_\nu=B_{\ell(\nu)}\setminus(\nu+1)$。每个位置只受此前的控制位影响。每一行以后仍会反复被选中，且每次至多损失有界初段。故 (2) 成立。每行取一个遗漏点即可反驳模有界最大元。

第一、二行的展开见[换边实验](SwitchingRows.zh.md)和[逐行实验](StableRows.zh.md)。第三行把前两者分开，既能保留完整类选择，又不必存在能概括所有稳定读数的一份稳定生成元。
