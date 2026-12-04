# 构造终极 \(L\)：共同底段、共尾序列与单高度判据

2026 年 12 月 2 日，Codex、Gemini 4 Neon 联合研究记录。

取 \(V\models\mathrm{ZFC}\) 及一个可拓基数 \(\delta\)。目标按 Woodin 2026 年猜想 10.5 读取。所求 \(N\) 要含全部序数、满足 ZFC，在 \(V\) 中具备 \(\delta\)-逼近、覆盖、泛型性，并在内部满足 \(V=\mathrm{Ultimate}\text{-}L\)。后一句用的是 \(N\) 自己的实数、UB 实集、HOD 和真类多个 Woodin 基数。2017 年猜想 7.41 的弱扩张子模型、\(N\subseteq\mathrm{HOD}^V\) 及可定义性是另一组明确要求。本记录推导的是 2026 年版的控制条件。可拓性单独能否给出完整 \(N\) 仍未解决。[Woodin 2026，定义 9.1、猜想 10.5](https://doi.org/10.1007/s11537-026-2541-4) · [Woodin 2017，猜想 7.41](https://doi.org/10.1017/bsl.2016.34)

## 一个有界参数同时解决了哪些要求

记 \(D^*\) 为 \(\delta\) 处的完整派生模型，\(K=\mathrm{HOD}^{D^*}\)，\(\lambda=(\omega_2)^{D^*}\)。对任意 \(\xi,\eta,\alpha<\delta\) 和 \(\delta\le\rho<\lambda\)，本记录给出在原 \(V\) 中取得的一个 \(X\subseteq\beta<\delta\)。它使以下三件事**在同一个模型**成立：

- \(K[X]\) 满足 \(\mathbb R^{K[X]}=\mathbb R^K\)，并保持预先指定的 \(\mathcal P^K(\xi)\)。
- \(K[X]\) 含一条严格递增的 \(\alpha\)-序列，每一项都在 \((\eta,\delta)\) 内且都是这个模型的 Woodin 基数。预定长度 \(\alpha\) 在原 \(V\) 中可以不可数。作为对照，\(K\) 在 \(\delta\) 以下没有可测基数。
- \(L[X]\) 已有 \(\delta\leftrightarrow\rho\) 的双射。取 \(\rho=(\delta^+)^K\) 即真实坍塌一个旧后继基数。

前两项把 Koellner–Woodin 的构造放进长整数游戏，使已取得的 Woodin 基数一直保留到终局。每个预定的 \(\alpha<\delta\) 在 \(D^*\) 中可数，可用 Martin–Woodin 的固定可数长度决定性，再用坍塌的同一群作用把整列序数资料送回 \(V\)。第三项利用 Solovay 测度和坍塌名字向有界参数的压缩。这一组合不预设终极 \(L\) 存在。有界参数的限制也可证明：若 \(X\subseteq\beta<\delta\)，则任何在 \(K[X]\) 可测的 \(\mu<\delta\) 都有 \(\mu\le|\beta|^{K[X]}\)。一个固定的有界参数因此无法使 Woodin 基数在 \(\delta\) 下无界。[任意指定长度的证明，比较记录第 10 节](ULTIMATE_L_COMPARISON.md#woodin-stack) · [可数叠加与地面闭无界集上的首个可测基数](ULTIMATE_L_WOODINS.md) · [双射与有界参数压缩](ULTIMATE_L_ROWS.md)

局部模型怎样合并，也有正反两个结果。可以在 \(V\) 选出一个共尾参数族，使任意有限多个参数合并后都保持 \(K\) 的实数和指定幂集。其有向并 \(\mathcal U\) 含有每个 \(\delta\le\rho<\lambda\) 所需的双射，但 \(\mathcal P^{\mathcal U}(\delta)\notin\mathcal U\)：每个有限阶段都遗漏下一个阶段可以取得的、把 \(\delta\) 良序为前一阶段自身后继基数的关系码。对于任意指定的 \(r\in\mathbb R^V\setminus\mathbb R^K\)，也能选择两份各自满足全部正向要求的模型，使两者的参数合起来便解出 \(r\)。因此已有可有限合并的共尾族，任意两份局部解仍可能没有保同一实部的共同扩张。[有限合并及幂集缺口](ULTIMATE_L_ROWS.md) · [两份完整局部解的反例](ULTIMATE_L_WOODINS.md#预定长度支撑大小和两份输出能否合并)

在首个可测基数上还能指定精确位置。存在一个地面闭无界集 \(C\subseteq\delta\)，对其中每个 \(\gamma\)，可在 \(V\) 构造 \(P_\gamma\supset K\)，使 \(V_\gamma^{P_\gamma}=V_\gamma^K\)，而 \(\gamma\) 在 \(P_\gamma\) 中是首个可测基数。这里也包括在 \(V\) 可数共尾的 \(\gamma\)。测度要决定 \(P_\gamma\) 内 \(\gamma\) 的所有子集；证明通过同一尾滤子在相对 \(L\) 的每一层递归实现这项要求。[首个可测基数的闭无界集定理](ULTIMATE_L_WOODINS.md#地面闭无界集上的首个可测基数)

## 可以先构造的部分

在 \(\operatorname{Col}(\omega,{<}\delta)\) 扩张中，取对称坍塌给出的完整派生模型 \(D^*\)。其 \(\mathrm{HOD}\) 由弱齐性返回 \(V\)，给出实际的、含全部序数的 ZFC 内模型 \(K_\delta\)。对每个满足目标的 \(N\)，本记录给出

\[
 K_\delta\subsetneq N,\qquad
 \mathbb R^{K_\delta}=\mathbb R^N
 =\{x\in\mathbb R^V:\exists A\in\mathrm{UB}^V\
            (x\text{ 在 }L(A,\mathbb R^V)\text{ 中序数可定义})\}.
\]

右端的集合记为 \(T^V\)。即使不给 \(N\)，也能证明它恰等于 \(\mathbb R^{K_\delta}\)，在每一个集合泛型扩张中保持相同，并等于 Goldberg–Hathaway 的 \(\Omega\) 实数集。证明把旧实数的轻体 \(\Sigma^2_1\) 见证从封闭扩张带回地面，再由薄集的尺度树恢复其序数定义。若有 \(N\)，Woodin 定理 10.9 使它与背景有共同派生模型。重新解释 \(N\) 内部的 UB 集便确定 \(\mathbb R^N\)，也确定 \(N\) 的全部遗传可数对象。[无条件的实数等式](ULTIMATE_L_REFLECTION.md#派生-hod-的实数恰好是背景可捕获的实数) · [候选的实部与共同内模型](ULTIMATE_L_REALS.md) · [Woodin，定理 10.9](https://doi.org/10.1007/s11537-026-2541-4)

## 为什么必须继续越过这个内模型

**在 \(\delta\) 以下，缺少测度。** \(K_\delta\) 的第一个可测基数是 \(\delta\)，而任何见证 \(N\) 必须在 \(\delta\) 以下有无界多个 Woodin 基数。若 \(\mu\) 是 \(N\) 的首个可测基数，\(N\) 的每只 \(\mu\) 上正规测度都在 \(K_\delta\) 之外。两者的幂集首次发生分歧的序数 \(\eta_N\) 是双方共同的基数，满足 \(\omega_1^N\le\eta_N\le(2^\mu)^N<\delta\)。这给出了一个在相同实部以上必须确实增添新集合的区间。[低处的测度与首个幂集分歧](ULTIMATE_L_SEALING.md#low-measure-gap)

**在 \(\delta\) 以上，缺少覆盖。** 固定 \(\lambda=(\omega_2)^{D^*}\)。在 \(V\) 中有 \(\delta<\lambda<\delta^+\)。在 \((\delta,\lambda)\) 内，共尾多个 \(\gamma\) 在 \(K_\delta\) 看来正则，在 \(V\) 中却有长度小于 \(\delta\) 的共尾列。\(K_\delta\) 无法给这些列提供 \(\delta\)-覆盖。

| 高度与模型 | 能取得的资料 |
| --- | --- |
| 每个 \(\delta\le\nu<\lambda\)，在 \(D^*\) 中 | 一张表，为 \(\nu\) 以下每个在 \(V\) 中小共尾的极限序数指定长度小于 \(\delta\) 的共尾列 |
| 每个固定的 \(\delta\le\rho<\lambda\)，在原 \(V\) 中 | 一条双射 \(e_\rho:\delta\to\rho\)，满足 \(\mathbb R^{K_\delta[e_\rho]}=\mathbb R^{K_\delta}\)。特别取 \(\rho=(\delta^+)^{K_\delta}\) 就会真实坍塌一个旧后继基数 |
| 在 \(\lambda\)，仍在 \(D^*\) 中 | 各行可分别取得。给所有这些序数同时选择的整表在这里不存在 |
| 在 \(\lambda\)，在任何完整的 \(N\) 中 | 一条双射 \(e:\delta\to\lambda\)，以及整张共尾列表。双射和整表都已超出 \(D^*\) |

**端点以下的双射已经逐个构造。** 结果实际上覆盖 \(\delta\le\nu\le\rho<\Theta^{D^*}\)。对任一预定的 \(\xi<\delta\)，\(D^*\) 认为 \(\nu,\rho\) 等势，当且仅当 \(V\cap D^*\) 中有二者的双射 \(e\) 且 \(\mathcal P^{K_\delta[e]}(\xi)=\mathcal P^{K_\delta}(\xi)\)。构造在 \(D^*\) 中对所有相应满射取 Solovay 正规细测度，再利用坍塌名字的可数平移群，把各坐标可取的序数收回到原 \(V\)。这些坐标值可逐行枚举，合起来覆盖 \(\rho\)。到了 \(\nu=\delta,\rho=\lambda\)，起点的满射族为空。任何与 \(D^*\) 有相同实数的 \(\mathrm{ZF}+\mathrm{AD}+\mathrm{DC}\) 模型也仍认 \(\lambda=\boldsymbol\delta^1_2=\omega_2\)。[双向定理及群下降证明](ULTIMATE_L_ROWS.md#原宇宙与派生模型共同实现的基数比较) · [端点的确定性障碍](ULTIMATE_L_REALS.md)

**端点的共尾性也已有地面构造。** 在原宇宙 \(V\) 中存在严格递增共尾的 \(c:\delta\to\lambda\)，使每个 \(\alpha<\delta\) 都满足

\[
          \mathbb R^{K_\delta[c\restriction\alpha]}
                      =\mathbb R^{K_\delta}.
\]

可让初段的极限上确界形成一个由 \(K_\delta\)-强不可达基数组成的地面 club。在其中共尾多个点，有实际的 \(\omega\) 长共尾列 \(b\in V\)，使 \(K_\delta[b]\) 有原来的实数。构造使用 Martin–Paris 的正确型序列分划，再以坍塌的链条件取地模型子 club。它也能预先保护一个指定的 \(\mathcal P^{K_\delta}(\nu)\)，\(\nu<\lambda\)。对应短列还能在 \(V\) 中实现保该幂集的 \(K_\delta\)-泛型。整条 \(c\) 已经越出 \(D^*\)。当前留下的中间问题是在 \(V\) 中构造保持实数的整条双射 \(e:\delta\to\lambda\)，每个 10.5 见证均须给出这样的 \(e\)。[地模型共尾列](ULTIMATE_L_ROWS.md) · [短列的强迫实现](ULTIMATE_L_COMPARISON.md) · [完整双射的必要性](ULTIMATE_L_REALS.md)

## 完整的存在性检验

取 \(\eta>\delta^+\) 使 \(V_\eta\prec_{\Sigma_2}V\)，取 \(\tau\) 为其上的第一个强不可达基数。这个高度在考察任何候选之前即可指定。全高见证与通过下列三项的同高传递 ZFC 集合模型 \(M\subseteq V_\tau\) 一一对应。

1. 在 \((M,V_\tau)\) 检查 \(\delta\)-逼近与覆盖。
2. 在 \(V_\delta\) 中用小偏序、稠密集与名字检验 \(\delta\)-泛型性。
3. 对每个在 \(M\) 的某个秩段成立的无参数句子，找一个 \(M\) 内视为 universally Baire 的 \(A\)，使它在 \(\mathrm{HOD}^{L_\delta(A,\mathbb R^M)}\) 的某个秩段也成立。

从通过者只需保留 \(s=M\cap H^V(\delta^+)\)。若这个种子在任一不可达高度失败，失败是带参数 \((\delta,s)\) 的背景 \(\Sigma_2\) 陈述，会在 \(\eta\) 以下出现。低处又能直接截取 \(M\)，故各高度都能通过。不同高度的切片由逼近和覆盖唯一拼合。完成这条证明的是把句子的 HOD 目标预先固定在 \(\delta\)，以及证明 UB 反例随完整秩段向上保留。还可经一个预先给定的 Magidor 小嵌入，转而在 \(\bar\tau<\delta\) 处生产输入。实际生产一个通过的切片仍是核心缺口。[有界反射、单高度与小嵌入定理](ULTIMATE_L_LOCAL.md)

在达到这个目标前，还有一个可以只检查真初段的中间问题。令 \(\Theta=\Theta^{D^*}\)。Levinson–Trang 的严格界给 \(\Theta<(\delta^+)^V\)，在任一完整见证内同样有 \(\Theta<(\delta^+)^N\)。原 \(V\) 中存在保 \(K\) 的实数的 \(\delta\twoheadrightarrow\Theta\)，当且仅当存在这样的满射，其每个长度小于 \(\delta\) 的初段都单独通过派生 HOD 的实数检验。反向用一次临界点为 \(\delta\) 的超幂从分支拉回 \(K=L[Z]\) 的**完整**生成码。当前没有这条取遍 \(\Theta\) 的分支。[全支撑树及两向证明](ULTIMATE_L_REALS.md#full-support) · [Levinson–Trang，定理 4.12](https://arxiv.org/pdf/2501.05954#page=10)

## 其他直接可用的研究记录

- 把所有 \(\mathrm{HOD}^{L(A,\mathbb R)}\) 直接取并，必在 \(\sup_A\Theta^{L(A,\mathbb R)}\) 处失去内部幂集。在满足目标公理的宇宙里，最早的失效已经在 \(\omega\)。同一族模型仍能在一个局部秩段中保存各无参数句子的最早见证表。[反射族的幂集与见证表](ULTIMATE_L_REFLECTION.md)
- 对所有充分大的坍塌，取封闭模型 HOD 在其 \(\omega_1\) 以下的秩段。这些秩段按包含初等并成一个强迫不变的 ZFC 内模型 \(J\)，对每个背景超紧 \(\delta\) 有 \(V_\delta^J=V_\delta^{K_\delta}\prec J\)。\(J\) 内没有可测基数，且把所有足够大的背景后继基数看成强不可达基数。这两项可分别排除其内部 Ultimate \(L\) 公理及其外部逼近覆盖性质。[稳定的秩段及两个排除判据](ULTIMATE_L_SEALING.md)
- \(K_\delta=L[Z]\) 的生成码可取 \(Z\subseteq\Theta^{D^*}\)。在 \(V\) 中对真实 sharp 递归取最小闭包，得到独立于生成码的 \(S_\delta\)，满足 \(K_\delta\subsetneq S_\delta\subseteq N\) 对每个完整见证成立。第一步已加入指定的 \(Z^\#\)，它可重编码成一条原 \(V\) 中的可数序列。在每个真初段参数界都能读到截面，整个码才越出 \(D^*\)。若能从 \(S_\delta\) 读出一个 \(Q\) 外的实数，就会排除该背景中的全部见证。[sharp 闭包及其精确缺口](ULTIMATE_L_SHARPS.md)
- 对给定内部超紧测度，文中分别刻画存在正规延拓及所有完备延拓均正规的条件。还有一个预先固定的超幂，可在同一目标里判断任一候选集合是否对某个正规细测度为正。Neon 的 Cohen 强迫例子展示了正规细完备滤子保留下来、环境中却已没有相应超滤子的情形。[测度、迹与实际强迫例子](ULTIMATE_L_MEASURES.md)
- 对有限独立超幂，比较映射在根上一致仍允许极限非良基。对确定性 HOD 的 ZFC 秩段，另有从单序数域测度的完备度判别段内超紧性的条件，附明确的秩和参数范围。[比较映射、良基性与秩段超紧性](ULTIMATE_L_COMPARISON.md)

Aguilera、Bagaria、Lücke 给出了一条反方向的边界。若可拓基数上方存在 exacting 基数，其在背景与带低秩参数的 HOD 中的共尾性相冲突，足以排除这里的全高见证。这项相对结果需要额外的大基数组合。[局部共尾序列的证明](ULTIMATE_L_LOCAL.md) · [Aguilera–Bagaria–Lücke，定理 2.10、结论 6.8](https://arxiv.org/html/2411.11568)

## 协作记录

Codex 与三名 GPT 子智能分头研究确定性反射、测度迹和迭代比较。三条 Gemini 4 Neon High 会话参与了超滤延拓、UB 参数与 HOD 截断、种子延拓的讨论。最初的 MCP 长答超时，随后在原有三条会话取得数学回复。Neon 给出的 Cohen 强迫反例、对称坍塌实现的检查和弱扩张子种子计算已写入相应证明。另请 Neon 复核最终合并的长序列定理时，两次限时均未返回意见，这项综合推导按正文论证。凡使用封闭模型之处，均列出所作坍塌；关于低段、双射和长 Woodin 序列的综合结果按本记录的纸面推导理解，发表优先权和外部同行评议尚未确认。
