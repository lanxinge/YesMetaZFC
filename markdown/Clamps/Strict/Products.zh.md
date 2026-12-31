# 可数全支撑把临界基数压到可数

## 用两条行序列决定下一行看哪里

设 $\kappa$ 为正则不可数基数，每一行用 $\kappa$ 上的一份正规测度作普通 Prikry 力迫。允许各行使用不同测度。对可数多行取全支撑乘积，则

$$
              \boxed{\quad \Vdash\ |\check\kappa|=\aleph_0 .\quad}
$$

更一般地，只要一个乘积可以投影到其中可数无穷多行的全支撑乘积，这个结论就适用。该坍缩使用的是一次同时延长无穷多行的能力。

**背景。** Golshani 在 [1] 询问不同支撑对 Prikry 乘积的影响。Hayut 在答复中给出相同测度的两个因子分出 Cohen 因子的办法，并将可数全支撑下的 $\kappa$ 压到至多地模型连续统。结合 Hamkins 对可数全支撑 Cohen 乘积的路径读数 [2]，相同测度时已能压到可数。这里给一个适用各行不同测度的直接构造。

**准备。** 在地模型将

$$
           S^\kappa_\omega=\{\delta<\kappa:
                                    \operatorname{cf}(\delta)=\omega\}
$$

分成 $\kappa$ 份互不相交的平稳集 $S_\alpha$，用 Solovay 平稳集分割定理 [3]。在扩张中仍按这张旧表读色。只在地模型的稠密性证明中使用平稳性。

将所有行重排成三元组 $(a_j,b_j,d_j)$，$j<\omega$。前两行给一条二进制指令，最后一行提供一个序数。这些字母以下也表示相应的泛型序列。

## 1　给定一个起点，得到一个序数

对每个 $j$ 定义

$$
       c_j(i)=\mathbf 1[a_j(i)<b_j(i)].
$$

在任一条件下，从超过两行已写长度的位置起，可以强制 $c_j$ 的任一指定有限字。先将两行干补到同一长度，再对每一位按所需大小关系先选较小者，再选较大者。每一行的余集无界，所以不需要它们相交。

给一个自然数起点 $m_0$。读 $d_j(m_j)$，再令 $m_{j+1}$ 等于 $c_j$ 从位置 $m_j$ 开始连续的零的个数，读到第一个一为止。若某处读不到一，则本次输出默认值。否则取

$$
                         \delta=\sup_j d_j(m_j).
$$

若 $\delta$ 在旧表的 $S_\alpha$ 中，输出 $\alpha$，否则输出零。这样只用一个自然数作自由输入。

**稠密性。** 给任意条件 $p$ 和 $\alpha<\kappa$。在地模型中，对每个 $j$，令 $X_j$ 为 $d_j$ 的余集。它们的极限点集的交为闭无界集。选

$$
                \delta\in S_\alpha\cap
                        \bigcap_{j<\omega}\operatorname{acc}(X_j)
$$

高于所有已经写入的序数，并取一列 $\beta_j$ 在 $\delta$ 下共尾。对每个 $j$，预先取 $m_j$ 大于该组三条干的长度。

在第 $j$ 组，补长 $d_j$，使 $d_j(m_j)$ 位于 $(\beta_j,\delta)$。在它以前需要补的只是有限多个点，$\delta$ 是 $X_j$ 的极限点。再令 $c_j$ 在 $m_j$ 起写 $m_{j+1}$ 个零和一个一。最后对每一行各自缩小余集，越过自己新添的干。

## 2　一次加强完成整条读数

全部三元组互不重叠。每一行只增加有限多个点，所以刚才的选择同时组成一个全支撑条件 $q\le p$。它强迫从第一个 $m_0$ 出发正好访问预定的位置。读出的序数都在 $\delta$ 以下并且共尾，故一定输出 $\alpha$。每个 $\alpha$ 都有一份稠密要求，因而上述读数满射到旧的 $\kappa$。

**坍缩的上沿。** 可数全支撑时，全部干列在地模型中至多有 $\kappa^\omega=\kappa$ 种。这里 $\kappa$ 可测，故正则且强极限。干列相同的两个条件逐行交余集就相容。因此该力迫满足 $\kappa^+$ 链条件，保留所有地模型中至少为 $\kappa^+$ 的基数。由此精确得到

$$
               \omega_1^{V[\text{泛型}]}=(\kappa^+)^V.
$$

**不同支撑。** 若允许先行缩小每一行的余集，但只准有限多行有非空干，上一页构造的 $q$ 不再合法。若连余集也只准有限多行受限制，则每次可直接在一条未用行的首项指定任意 $\alpha<\kappa$，也会坍缩到可数。三种规定不能混用。

**参考。** [1] M. Golshani 提问及 Y. Hayut 答复，[Questions about Prikry forcing and Cohen forcing](https://mathoverflow.net/questions/164103/questions-about-prikry-forcing-and-cohen-forcing)，问题 1.2。 [2] J. D. Hamkins 等，[Products of Cohen forcings](https://mathoverflow.net/questions/193936/products-of-cohen-forcings)，可数矩阵的读取。 [3] T. Jech，[Stationary Sets](https://personal.science.psu.edu/txj1/preprints/stat.pdf#page=6)。这里只主张给出上述直接证明，没有断言问题的文献状态。
