# 排程的精确条件与只取上端点的后继归纳

本篇只讨论 $\mathfrak b=\omega_1<\mathfrak s=\mu$。论文 7.2 通过短 club 的一致截面安排截止前的测试。以下给出另一种后继步。在 $\lambda<\aleph_{\omega_1}$ 时，只须每个相关极限点上有一条无界序列，且这条序列的每个不可数子列都被一张较早的可数表无限命中。序列之间无须相容，甚至不要求序列连续。每次只记录一个**上端点**和一个区间内的编号。

以下标号对应 *Cardinal Conditions for MAD Families with Pseudocompact Hyperspaces* 的 12 月 8 日稿。§1 采用文献已有的 $P(\mu,\omega_1)$ 记号。它和原稿写作单个字母 $P$ 的 MAD 存在性命题有区别。§§2–5 给出纸面推导，未宣称下面的组合条件在 ZFC 中恒成立。

## 1　截止前命中与原排程等价

按 [Mildenberger–Raghavan–Steprāns，Definition 2，第 2 页](https://arxiv.org/pdf/1204.1810#page=2)，$P(\mu,\omega_1)$ 要求有一列可数无穷集
$$
 u_\alpha\subseteq\alpha\qquad(\omega\le\alpha<\mu),
$$
使得每个有界的 $X\subseteq\mu$，若 $\operatorname{otp}X=\omega_1$，则存在 $\alpha<\sup X$ 使 $u_\alpha\cap X$ 无限。这一版本只限定可数基数，没有要求 $u_\alpha$ 的序型为 $\omega$。采用另一种约定时要同时注意参数次序与序型，例如 [Campero-Arena 等，Definition 4.11，第 18 页](https://www.matmor.unam.mx/~oguzman/ForcingPropertiesQuotients.pdf#page=18)。

**命题 1.1。** $P(\mu,\omega_1)$ 与原稿命题 9.1 最终高度处需要的表排程等价。中间高度若还要处理 $\sup X=\mu$，只须在命中条件中同样加入这类 $X$。

**证明。** 从排程取每个被使用的无限表中针对整表的一次测试所在位置 $\alpha$，令 $u_\alpha$ 为该表。测试位置互异，且严格高于该表的上确界。空余位置用 $\omega$ 填补，若要求在 $\alpha=\omega$ 处为真子集，可改用偶数。反向给每个 $\alpha$ 安排 $u_\alpha$ 的全部无限序数初段，包括整表，每段安排 $\omega_1$ 个测试。总共只需 $\omega_1$ 个位置。

把高度分成 $[\omega_1\cdot\xi,\omega_1\cdot(\xi+1))$。基数高度 $\mu\ge\omega_1$ 时这些块正好填满 $\mu$。在每块中，把一类预留的奇数余数位置划成 $\omega_1$ 个各有 $\omega_1$ 个元素的不交集合，一份给一个 $\alpha$。删去不超过 $\alpha$ 的位置后仍有 $\omega_1$ 个，故所有测试可放在该块内 $\alpha$ 之后。若 $\alpha<\gamma=\sup X$，则 $\operatorname{cf}\gamma=\omega_1$，所以 $\gamma$ 不可能严格落在 $\alpha$ 所在块的右端以前。全部测试均早于 $\gamma$，并严格高于 $\sup u_\alpha$，即使 $\sup u_\alpha=\alpha$ 也成立。仍可保留所有偶数余数、极限层以及另一类奇数余数给原稿 4.3 的正分割。$\square$

因此只要证明这个命中条件，就可直接从原稿 §7.2 的分歧论证接到定理 5.1。既不需要无贯穿性，也不需要在同一高度再证明命题 9.1 的每个充分条件。逆向的等价只针对这套排程，不把它宣称为 MAD 存在的必要条件。

## 2　先把区间编号缩到一份 $\omega_1$ 大的集合

**引理 2.1。** 若 $\omega_1\le\lambda<\aleph_{\omega_1}$，可预先给出一个大小至多 $\lambda$ 的族 $\mathcal R_\lambda\subseteq[\lambda]^{\le\omega_1}$，使任何 $\langle t_i:i<\omega_1\rangle\in\lambda^{\omega_1}$ 都有一个 $R\in\mathcal R_\lambda$ 满足
$$
 |\{i<\omega_1:t_i\in R\}|=\omega_1 .
 \tag{2.1}
$$

**证明。** 对基数归纳。$\lambda=\omega_1$ 用 $\{\omega_1\}$。后继 $\lambda>\omega_1$ 时整列有界，在每个非空真初段上用它的基数代表搬运归纳族。大小不超过 $\omega_1$ 的初段直接取全段。若为极限基数，因下标是可数极限序数，其共尾度为 $\omega$。用可数列真初段穷尽它。至少一个初段承载不可数多个下标，对这个子列应用归纳即可。总大小至多 $\lambda$。$\square$

给每个 $R$ 固定一个大小至多 $\omega_1$ 的族 $\mathcal H_R\subseteq[R]^{\le\omega}$，使 $R$ 的任意可数子集包含在某一项中。$R$ 可数时取自己，否则取一个 $\omega_1$ 枚举的可数初段。这个两步选择很重要。先保留不可数多个下标，等到端点被命中后，才挑包含对应编号的可数表。如果提前对两列各自只保留一个无限子集，两个无限子集完全可能互不相交。

引理不适用于 $\lambda=\aleph_{\omega_1}$。更一般地，若 $\lambda>\omega_1$ 且 $\operatorname{cf}\lambda=\omega_1$，给任一大小至多 $\lambda$ 的候选族，按 $\omega_1$ 个真小子族连续递增穷尽它。第 $i$ 步取 $t_i$ 在当前子族的并之外。并的大小小于 $\lambda$，故能取到。任何固定 $R$ 只可能在可数多个下标上命中。这解释了后一归纳的精确上界。

## 3　只用上端点

令 $\omega_1\le\lambda<\aleph_{\omega_1}$，$\theta=\lambda^+$。在 $\lambda$ 处已有包括右端点的排程。考虑下列条件。

* 有 club $D\subseteq\theta$。对每个 $\xi<\theta$，有不超过 $\lambda$ 张可数表组成的族 $\mathcal U_\xi$，表中元素是 $\theta$ 以下序数。
* 对每个 $\gamma\in D$、$\operatorname{cf}\gamma=\omega_1$，有无界的 $A_\gamma\subseteq\gamma$。对每个严格递增共尾的 $\langle a_i:i<\omega_1\rangle$，若全部 $a_i\in A_\gamma$，则有
  $$
   \xi<\gamma,\qquad U\in\mathcal U_\xi,\qquad U\subseteq\gamma,\qquad
   |\{i:a_i\in U\}|=\aleph_0 .
   \tag{3.1}
  $$
  允许 $U$ 含该序列之外的点，也允许 $\sup U\ge\xi$。

**定理 3.1。** 在上述范围内，已有 $\lambda$ 处排程时，式 (3.1) 连同两条条件等价于 $P(\theta,\omega_1)$。因此可用作论文 7.2 的后继步。

**必要性。** 取 $D=\theta$，$A_\gamma=\gamma$，$\mathcal U_\xi=\{u_\xi\}$，低于 $\omega$ 时取空族。对给定共尾序列直接应用 §1。

**充分性。** 令 $e:\theta\to D$ 为递增连续枚举。对 $u<\theta$ 记
$$
 r(u)=\operatorname{otp}(D\cap u).
$$
对非零极限 $\gamma<\theta$，若 $u<e(\gamma)$ 则 $r(u)<\gamma$，且当 $u$ 共尾地趋近 $e(\gamma)$ 时 $r(u)$ 在 $\gamma$ 中无界。对每个 $0<v<\theta$ 预选**一张**
$$
 g_v:\lambda\cdot v\hookrightarrow\lambda .
$$
它存在，因为 $|v|\le\lambda$。这里只用上端点，以前各点放在哪个间隔一概不用记录。

把 $\theta$ 分成 $I_\beta=[\lambda\cdot\beta,\lambda\cdot(\beta+1))$，在每块内移植原有排程。另在每个 $\beta$ 处取所有 $\xi<e(\beta)$、$U\in\mathcal U_\xi$ 且 $U\subseteq e(\beta)$。对所有 $R\in\mathcal R_\lambda$、$h\in\mathcal H_R$ 预置
$$
 H(U,h)=\bigcup\{g_{r(u)}^{-1}[h]:u\in U,\ 0<r(u)\le\beta\}.
 \tag{3.2}
$$
每项是可数集，因为输入点可数、每个 $g_v$ 单射。表中元素严格小于 $\lambda\cdot\beta$。每个 $\beta$ 处有至多
$$
 |e(\beta)|\cdot\lambda\cdot|\mathcal R_\lambda|\cdot\omega_1
 \le\lambda
$$
项，故所有无穷表的全部测试都能放在 $I_\beta$ 内严格高于块首的位置。按原稿 7.2 将旧的非可调指令从 $\omega\cdot\xi+n$ 移至 $\omega\cdot\xi+8n+1$，给新测试和正分割各留一类奇数余数即可。有限延迟不越过极限截止点。

验证命中。设 $X\subseteq\theta$ 的序型为 $\omega_1$。若其上确界在某块左开右闭的范围内，由块内排程处理一个尾段。否则
$$
 \sup X=\lambda\cdot\gamma,\qquad
 \gamma<\theta\text{ 为极限},\quad \operatorname{cf}\gamma=\omega_1 .
$$
这里 $\theta$ 正则且大于 $\omega_1$。按顺序写 $X=\{x_i:i<\omega_1\}$。从 $A_{e(\gamma)}$ 递增共尾地挑 $a_i$，使
$$
 0<r(a_i)<\gamma,\qquad x_i<\lambda\cdot r(a_i).
$$
每个阶段只跳过可数多个先前端点并满足一项下界，故可取。可另要求 $a_i$ 高于一条固定共尾列的第 $i$ 项。

置 $t_i=g_{r(a_i)}(x_i)$。先由式 (2.1) 取 $R$ 和不可数的好下标集 $J$。按递增顺序枚举 $J$ 后，$\langle a_i:i\in J\rangle$ 仍共尾。由式 (3.1) 取 $\xi<e(\gamma)$ 和 $U\subseteq e(\gamma)$ 命中其中无限多个端点，记相应下标集为 $I$。再取 $h\in\mathcal H_R$ 包含 $\{t_i:i\in I\}$。由 $\operatorname{cf} e(\gamma)=\omega_1$，可选 $\beta<\gamma$ 使 $\xi,\sup U<e(\beta)$。则
$$
 \{x_i:i\in I\}\subseteq H(U,h),\qquad
 \lambda\cdot(\beta+1)<\lambda\cdot\gamma .
$$
整张表的全部测试都在截止点之前，证毕。$\square$

## 4　哪些已有条件给出所需的单列命中

### 4.1　Fuchino–Soukup 的包含式

[Fuchino–Soukup，§2 第 4 页](https://arxiv.org/pdf/math/9605208#page=4) 的 $\square^{***}_{\omega_1,\lambda}$ 给出一个 club 和一列集合 $C_\alpha$。对 club 中共尾度至少为 $\omega_1$ 的 $\gamma$，$C_\gamma\subseteq\gamma$ 无界，且每个 $C_\gamma$ 的可数子集都**包含于**某个较早的、包含于 $\gamma$ 的可数 $C_\xi$。只保留共尾度恰为 $\omega_1$ 的那些要求，就足以给出式 (3.1)。令 $A_\gamma=C_\gamma$，每个较早的可数集合只需一张表。对所给子列选前 $\omega$ 项即可。

这里的包含比要求逐个枚举所有可数子集有实质意义。若要求一个 $\omega_1$ 共尾序列的每个有界可数子集都**等于**某个先前的表，则仅一段可数无穷前缀就有 $\mathfrak c$ 个子集。先前的指标至多 $\lambda$ 个，故推出 $\mathfrak c\le\lambda$。在 $\lambda<\mathfrak s$ 的目标应用中这与 $\mathfrak s\le\mathfrak c$ 冲突。不能把 [Foreman–Magidor 的等式版本](https://projecteuclid.org/journals/notre-dame-journal-of-formal-logic/volume-46/issue-3/On-Ideals-Related-to-I%CE%BB/10.1305/ndjfl/1125409328.pdf#page=3) 直接列为此处有用的背景假设。

**包含式还可去掉高度限制。** 任意 $\lambda>\omega_1$ 若有 $H_{\omega_1}(\lambda)$ 和包含式的共尾度 $\omega_1$ 部分，式 (3.2) 仍成立，只把 $h$ 直接取自 $H_{\omega_1}(\lambda)$ 的见证族并加上所有单点集。确实，若某个 $t$ 重复无限次，用单点集。否则有不可数多个不同 $t_i$，先用相遇族取得无限多个命中，再用包含式给这批下标的端点找同一个较早表。后者只对一批已经选定的可数子集作包含，故不需要引理 2.1。这个版本不声称任意高度仅靠式 (3.1) 足够。

### 4.2　论文的短列表直接给出式 (3.1)

假设在 $\theta=\lambda^+$ 上有原稿引理 7.2 的列表，并有 $H_{\omega_1}(\lambda)$。对每个极限 $\xi$、每个 $B\in\mathcal C_\xi$ 和相遇族的每个 $h$，把
$$
 \{b\in B:\operatorname{otp}(B\cap b)\in h\}
$$
放在 $\mathcal U_\xi$ 中。因秩函数单射，每张表可数，每行至多 $\lambda$ 张。取 $D$ 为全体序数，$A_\gamma$ 为引理给出的 club。对任意共尾子列，子列在该 club 上的秩组成一个 $\omega_1$ 元集，用某个 $h$ 命中无限多个。取 $\xi$ 为严格高于这些点的一个积点，$B=A_\gamma\cap\xi$ 已在该行。各点的秩未变，所以这张表命中所需子列。若希望 $A_\gamma$ 长度恰为 $\omega_1$，只需事后缩短，原来的 $\mathcal U_\xi$ 保留。

### 4.3　首个奇异基数处的更直接比较

取 $\lambda=\aleph_\omega$。对每个 $B\in\mathcal C_\xi$ 且 $|B|<\lambda$，选一族对 $[B]^{\le\omega}$ 按包含共尾的可数集，至多 $\lambda$ 个。存在性由原稿 3.1(i) 对 $\aleph_n$ 的归纳，有限或可数时直接取 $B$。对每个 $\gamma$ 的见证 club $C$ 和任意可数 $x\subseteq C$，在 $x$ 上方取积点 $\xi$。$C\cap\xi$ 为真初段，序型严格小于 $\lambda$，所以 $x$ 已被该行的一张可数表包含。这给出每行允许 $\lambda$ 张表的包含式。

要改成每行一张，可将全部可数表枚举到 $\theta$ 以下的后继指标。每行 $\xi$ 的所有编号有共同严格上界 $b(\xi)<\theta$，在闭于 $b$ 的 club 上，原本来自较早行的每张表仍提前出现。极限指标用来存放本行选定的无界序列。若从完整弱方阵出发就可同时处理所有不可数共尾度，得到 Fuchino–Soukup 的结论。这是[该文 Lemma 4(b)](https://arxiv.org/pdf/math/9605208#page=4) 在首个奇异基数处的计算。对一般 $\lambda$，不能从 $|B|<\lambda$ 就自动断定可用不超过 $\lambda$ 个可数集作包含共尾族。

## 5　对第 9 节和问题 10.1 的后果

**推论 5.1。** 假设 $\mathfrak b=\omega_1<\mathfrak s\le\aleph_{\omega_1}$。只要每个奇异 $\lambda<\mathfrak s$ 都满足 §3 的条件，就有原文 $P_{\mathfrak c}$。

**证明。** 在 $\omega_1$ 和 $\omega_2$ 用原稿 7.1 的基步及 $H_\omega(\omega_1)$。在更高的后继处，正则前驱用[现有 Shelah 行提取](MAD_INNER_MODELS.md)及原稿 7.2，奇异前驱用定理 3.1。每一步的 $\lambda<\aleph_{\omega_1}$，满足引理 2.1。对小于 $\aleph_{\omega_1}$ 的极限基数，按原稿 9.1 在 $[\rho,\rho^+)$ 内移植排程。未被这些段处理的截止点只能是共尾度为 $\omega_1$ 的极限基数，这在所给开区间内不存在。若最终高度正是 $\aleph_{\omega_1}$，只处理有界 $X$，故也不需在终点排程。按 §1 和原稿 §7.2、定理 5.1 收尾。$\square$

特别地，在问题 10.1 的 $\mathfrak s=\aleph_{\omega+1}$，**只有 $\aleph_\omega$ 这一处**需要新假设。甚至只要有 Fuchino–Soukup 包含式的共尾度 $\omega_1$ 部分就够。反过来，若所问的 $P$ 失败，则每一套 §3 的较早表都在平稳多个 $\gamma\in\aleph_{\omega+1}\cap\operatorname{cof}(\omega_1)$ 处失败。确切地，对每个这样的 $\gamma$，**任给**无界 $A\subseteq\gamma$，都可取一条严格递增共尾的 $\omega_1$ 子列，使每一张较早且包含于 $\gamma$ 的表只命中有限多个点。否则成功点将包含相对 club，恰为式 (3.1)。这是一个可直接检验的反例要求，尚未证明这种反例在 ZFC 中不能存在。若把对分歧集的要求改为只处理序型 $\omega_2$，可以从原稿 4.1 的另一个方向着手。[三角阵上的必要条件](MAD_BLOCK_REDUCTION.md)把此时的剩余问题压到 $\aleph_1$ 个两两有限交的集合。

还可以把**普通搜索**和**块搜索**的截止高度分开。若 $\mathfrak s(\mathrm{ED}_{\rm fin})<\aleph_{\omega+1}$，只要排程到 $\aleph_\omega$，再用 $\mathfrak s\le\mathfrak a$ 处理普通搜索即可，见[三角阵分裂数篇](MAD_COLUMN_SPLITTING.md)。假想反例给出的极大族还必须通过[同步取列](MAD_SIMULTANEOUS_COLUMNS.md)的检验。

## 6　移植选择

若目标是原稿引理 9.3，就要宽度一的方阵。若目标是推论 1.5 的无 Woodin 分支，纸面上可以只作 §3 的单列命中。给定较强输入，基本截面计数后用 §4.2 就能接入。另一方面，若后续直接从前鼠给出了较早的可数表，定理 3.1 不再要求保存生成这些表的结构或整条相容序列。这里只比较逻辑上充分的输入，没有给出它们之间严格的独立性分离。

## 7　保留编号时，只需共尾多个可读取的截面

下面的版本适用于**任意** $\lambda>\omega_1$，专供只用孤立指标的提升。设 $\lambda$ 已有含右端点的排程，且有 $H_{\omega_1}(\lambda)$。令 $\theta=\lambda^+$，$D\subseteq\theta$ 为 club。每个 $\xi<\theta$ 给一族 $\mathcal B_\xi$，至多 $\lambda$ 项，成员是 $\xi$ 的子集。只要求对每个 $\alpha\in\operatorname{acc}(D)$ 且 $\operatorname{cf}\alpha=\omega_1$，有无界集 $A\subseteq\alpha$，满足
$$
 \operatorname{otp} A\le\lambda,\qquad
 \{\xi<\alpha:A\cap\xi\in\mathcal B_\xi\}\text{ 在 }\alpha\text{ 中无界}.
 \tag{7.1}
$$
**不要求 $A$ 闭，也不要求在它的任何指定积点可读。** $A$ 的点也无须落在 $D$ 中。

**定理 7.1。** 式 (7.1) 足以把排程从 $\lambda$ 推到 $\lambda^+$。

**证明。** 仍用 §3 的 $e,r,g_v,I_\beta$，再取固定单射 $\pi:\lambda^2\to\lambda$。给每个 $\beta$，遍历 $\xi<e(\beta)$、$B\in\mathcal B_\xi$ 以及固定相遇族中的 $h$。只保留 $\operatorname{otp} B\le\lambda$ 的行。对 $u\in B$ 写 $p_B(u)=\operatorname{otp}(B\cap u)$。预置
$$
 H(B,h)=\{x:\exists u\in B\ \bigl(
 0<r(u)\le\beta,\ x<\lambda\cdot r(u),\
 \pi(p_B(u),g_{r(u)}(x))\in h\bigr)\}.
 \tag{7.2}
$$
对每个输入码，$\pi$ 确定一对值，第一坐标在 $B$ 中至多命中一个 $u$，第二坐标经单射逆像至多命中一个 $x$。故表仍可数。每块至多 $\lambda$ 张表，元素全在块首以下，按 §3 的相同预留法放置。

遇到跨块的 $X$，令 $\sup X=\lambda\cdot\gamma$。取 $\alpha=e(\gamma)$，则 $\alpha\in\operatorname{acc}(D)$ 且 $\operatorname{cf}\alpha=\omega_1$。用式 (7.1) 的 $A$，对 $X$ 的升序枚举 $x_i$ 取严格递增的 $a_i\in A$，使 $x_i<\lambda\cdot r(a_i)$。码
$$
 z_i=\pi(p_A(a_i),g_{r(a_i)}(x_i))
$$
彼此不同，因而有一张 $h$ 命中无限多个。所涉及的 $a_i$ 可数，在 $\alpha$ 中有界。由式 (7.1) 取一个严格高于这些端点的可读位置 $\xi<\alpha$，令 $B=A\cap\xi$。再取 $\beta<\gamma$ 使 $\xi<e(\beta)$。此时每个被选的端点都满足 $p_B(a_i)=p_A(a_i)$，所以式 (7.2) 同时找回所有相应的 $x_i$。又 $\beta+1<\gamma$，故全部测试早于截止点。$\square$

这个版本还有一个计数上的好处。可以先在正确计算 $\theta$ 的内模型里为**所有**相关极限序数作出式 (7.1) 的见证，再只传出这些已选的无界集、可读位置、截面表和宽度单射。无界性、保序枚举以及截面等式都是同一组集合上的事实。上推时并不需要每个外部可数集在源模型中可数，也不需要把 $\operatorname{cf}^V\alpha=\omega_1$ 反射给源模型。

## 8　把截面出现的时间当作新序数

首次坍缩的应用给出的是晚些才出现的截面。这里证明，在 §7 允许重选无界集的意义下，两种输入等价。变换对同一行中每张表只输出一张表。

**引理 8.1。** 沿用 §7 的 $\lambda,\theta,D$。给定 $\mathcal L_t\subseteq\mathcal P(t)$，$|\mathcal L_t|\le\lambda$。对每个所需的 $\alpha$，设有 $A\subseteq\alpha$ 无界，$\operatorname{otp} A\le\lambda$，并且对每个 $u\in A$，存在 $t<\alpha$ 和 $B\in\mathcal L_t$ 使
$$
 u\in B,\qquad B\cap(u+1)=A\cap(u+1).
 \tag{8.1}
$$
则可以同时制出每行宽度仍至多 $\lambda$ 的 $\mathcal B_t$，使每个这样的 $\alpha$ 有一个无界 $A'\subseteq\alpha$ 满足
$$
 \operatorname{otp} A'\le\lambda,\qquad
 t\in A'\Longrightarrow A'\cap t\in\mathcal B_t .
 \tag{8.2}
$$
逆向，(7.1) 已蕴含 (8.1)。

**证明。** 对任意集合 $X$ 和 $u\in X$，令 $s_X(u)$ 是首次有一张表在 $u+1$ 上与 $X$ 相同且含 $u$ 的行号，若不存在则不定义。此函数有三条性质。第一，$u<s_X(u)$，因为行中各表包含于行号。第二，$s_X$ 在已定义处非降，较长初段的任何见证也见证较短初段。第三，$s_X(u)$ 只依赖 $X\cap(u+1)$。

对 $B\in\mathcal L_t$，各个 $s_B(v)$ 都存在且至多为 $t$。定义
$$
 B^*=\{s_B(v):v\in B,\ s_B(v)<t\},\qquad
 \mathcal B_t=\{B^*:B\in\mathcal L_t\}.
$$
因此仅用到第 $t$ 行和前面的行，不用知道正在处理哪个 $\alpha$。令 $A'=s_A[A]$。由 (8.1) 及第一、二条，$A'\subseteq\alpha$ 无界且序型不增。若 $t=s_A(u)$，取第 $t$ 行任一见证 $B$。对 $v\le u$，两边的点及其首次出现位置完全相同。两边在 $u$ 以后的点，首次出现位置均不小于 $t$。故
$$
 A'\cap t=B^* .
$$
即使 $B$ 在 $u$ 后立刻偏离 $A$，或者很多点在同一站第一次出现，这个等式仍成立。反过来，在 (7.1) 中对 $u$ 取一个严格较大的可读截点，其表就是 (8.1) 的见证。$\square$

**范围。** 这一步保持序型上界和宽度。$A'$ 不要求闭，(8.2) 也不宣称在每个积点读出相容的 club。若完整的行列在一个算对 $\theta$ 的内模型里，首次出现只检查同一批较早行和相同的有界等式，因此这次重编号可以在上推前完成。

[归档中的对应篇目](MAD_INNER_MODELS.md#覆盖探索归档)　`MS_SQUARE.md` 对应「宽度一的方阵」。`MS_TRACE_LISTS.md` 对应「基本截面计数」。`MS_DEADLINE.md` 对应「只用孤立指标的提升」。`MS_APPROACHABILITY.md` 对应「首次坍缩的应用」。
