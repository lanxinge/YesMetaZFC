# 一次序零测度和两次选择构造

这里展开 [JS 4.4、4.20](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=8) 在本题所选高度的使用。取 $\Omega=\mu^+$，$\mu$ 为奇异强极限。工作高度的厚集参数记为 $\chi$。假定已有一只高度 $\Omega$、有最大基数的可迭代前鼠 $P$，不预设其稳定。记
$$
 \gamma=\operatorname{lgcd}(P),\qquad
 d=(\operatorname{cf}\gamma)^P,\qquad
 \delta=\operatorname{cf}^V\gamma=\operatorname{cf}^V d .
$$
$P$ 有带序列的分离和替代，因每个成员的真实大小小于正则 $\Omega$，对有限公式的见证取闭点即可。

## 1　不稳定时新的最大基数在哪里

若 $P$ 不稳定，取 $d$ 上第一条第一型总行给出的正规测度 $D$，以 $j:P\to U$ 表示超幂图。由[高处种子篇 §1](MS_HIGH_SEEDS.md) 的最早行计算，$d$ 在 $U$ 中不再可测。$d<\gamma$，因为不存在以最大基数为临界点的内部总行。故 $\gamma$ 在 $P$ 中奇异，取一张严格递增连续的共尾基数列 $g:d\to\gamma$，各项无限。置
$$
 L=\sup j[\gamma]=j(g)(d) .
$$
在 $U$ 中 $L$ 是基数，且 $\operatorname{cf}^U L=d$。每个 $\xi<\gamma$ 的像以前只用遗传大小小于 $\gamma$ 的函数。$J_\gamma^P$ 的真实大小小于 $\Omega$，故 $j(\xi)<\Omega$。又 $\gamma<\Omega$，所以 $L<\Omega$。

**上面的后继恰好是 $\Omega$。** 在 $P$ 中令 $h(\zeta)=(g(\zeta)^+)$，于是 $(L^+)^U=j(h)(d)$。对每个 $\beta<\Omega$，递归选 $f_\beta\in\prod_{\zeta<d}h(\zeta)$。对非零 $\beta$ 取规范满射 $p_\beta:\gamma\to\beta$，令
$$
 f_\beta(\zeta)=
 \sup\{f_{p_\beta(v)}(\zeta)+1:v<g(\zeta)\},\qquad f_0(\zeta)=0 .
$$
各 $h(\zeta)$ 是低于最大基数的正则后继，故所得值合法。对任何一次指定的 $\beta$，只在 $P$ 内作一段集合长递归，规范选择保证各段相容。若 $\beta'<\beta$，从 $g(\zeta)$ 越过 $\beta'$ 的一个原像起，$f_{\beta'}(\zeta)<f_\beta(\zeta)$。因而 $\beta\mapsto j(f_\beta)(d)$ 将 $\Omega$ 严格递增嵌入 $(L^+)^U$。反向用 $\Omega$ 是真实基数及 $L<\Omega$。得到
$$
 (L^+)^U=\Omega .
$$
所以 $U\parallel\Omega$ 是稳定 collapsing weasel，最大基数 $L$ 的外部共尾度仍为 $\delta$。稳定性只用 $d$ 的后继及测度测试已在这一基数层。若原来 $\gamma=\mu$，对 $\xi<\mu$ 还可用 $2^{\max(\omega,|d|,|\xi|)}<\mu$ 数出 $j(\xi)<\mu$。故 $L=\mu$，连最大基数的数值也保持。

这里使用实际一步迭代的可迭代性。对来自构造输出的根或其初等壳，记录这一步后将所需真段回溯到较早阶段。再对短树用[分支递推](MS_SURVIVAL.md)，正则长度的最后选择用[长分支篇](MS_LONG_BRANCH.md)。对高处已算对后继的真段同样保留其来源，不能从任意抽象的单个超滤推出这种策略。

## 2　为什么可以在构造前先知道要禁止什么

先运行只禁 $\chi$ 的极大构造。如果输出有无界多基数，由[堆栈共尾度](MS_STACK_TOP.md)及[长比较篇 §4](MS_LONG_END.md)，同一高度不能还有稳定 collapsing 见证。前节又能把所用的不稳定见证改成稳定的，故这一路走[厚壳篇](MS_HULL.md)。

若已有 collapsing 见证，先用 §1 稳定它，再禁止 $\chi,\delta$ 重新构造。第二次不能输出 mini-universe，理由同上。任意两只稳定 collapsing 见证作普通比较，短树上两边各自保持最大基数的外部共尾度，见[稳定高度篇](MS_STABLE_HEIGHT.md)。该证明没有在普通树上用到两边这个共尾度预先相同。两方均有最大基数，比较在 $\Omega$ 前停止。真初段或两侧下降由高度、健全性与相容行排除，故两图到同一模型，两个共尾度相等。再用 §1，未稳定前就有相同的 $\delta$。

于是第二次输出的最大基数的内部共尾度，在外部共尾度为 $\delta$。由[禁止共尾度经过核心](MS_THICK_TRANSFER.md)，这里没有内部总行，故输出稳定。取其定义壳的坍塌，入口来自这一次的实际构造。若两次禁止的参数相同，只取一次即可。

## 3　局部应用只认最大基数的外部共尾度

在低处取 $\chi=\operatorname{cf}^V\mu$。由高处在 $\mu$ 算对后继的前鼠截到 $\mu^+$，得以 $\mu$ 为最大基数的见证。依 §1 稳定后，最大基数仍是 $\mu$。令 $W$ 为 §2 第二次构造输出 $R$ 的定义壳坍塌。由[厚集传输篇 §2](MS_THICK_TRANSFER.md)，$W$ 高 $\Omega$，稳定，且由任意 $\chi$-club 生成。最大基数不小于 $\mu$。与刚才的稳定见证比较即得
$$
 \operatorname{cf}^V\gamma_W=\operatorname{cf}^V\mu=\chi .
$$
这里只把共尾度沿普通树传递，没有从两边最大基数的像相等就推出原序数相等。

这正是[低处稳定高度](MS_STABLE_HEIGHT.md)、[厚集传输](MS_THICK_TRANSFER.md)和[局部弱覆盖](MS_LOCAL_COVERING.md)所用的性质。求该 $W$ 自己的正确低后继即可在 $W$ 中完成[首次坍缩](MS_FIRST_COLLAPSE.md)和[提前出现的截面](MS_APPROACHABILITY.md)。不需要在这一局部结论之前把 $W$ 的最大基数认成一个给定序数，也不需要假设所有高度上的 $W$ 已拼成同一个真类。若要取得指名的统一 $K_*$ 的版本，再接 [JS 6.1–6.3](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=32) 的局部定义与拼合。
