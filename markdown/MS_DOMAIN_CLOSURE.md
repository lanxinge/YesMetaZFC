# 强除子的低函数测试有共同界

承接[原鼠凝聚](MS_PROTO_CONDENSATION.md)。在 [SZ 3.10–3.11，第 76–80 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=76) 的原鼠行中，先沿用目标给出的 $\mu,q$，不要求它们已在较低行胜出。本篇证明这些位置本身构成闭无界集时所需的强性。主要步骤是把式 (29) 加强为**任一有界批次的全部低迹都有共同的层界**。

## 1　闭点和最高点

仍在 $W$ 内工作。令 $\tau\in\operatorname{acc}T$，$\operatorname{cf}\tau>\omega$。记 $M=(J_\nu,F)$，$\mu=\operatorname{crit}F<\kappa$，$\lambda=F(\mu)$，$\tau=(\kappa^+)^M\le\lambda$。$J_\vartheta$ 给出 $F$ 的全部输入。对函数、有限元组等使用固定的序数配对，$F(f)$ 表在低商中相应函数的像。对 $\mu<\xi\le\vartheta$，记
$$
 C_q(\xi)\quad\Longleftrightarrow\quad
 \forall f\in J_\xi\ \left(f:\mu\to\mathcal P(\mu)
 \ \longrightarrow\
 \forall i<\mu\quad F(f)(q,i)\cap\mu\in J_\xi\right).
 \tag{1}
$$
这里 $q$ 按有限序列读。输入函数在 $\mu$ 的有限幂上的版本也可按同一配对读。

若 $M=N_\tau(\mu,q)$，由 [SZ 2.13、2.24](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=56)，$C_q(\vartheta)$ 恰好表示该除子强。具体地，在 $N_\tau$ 用 $\mu$ 以下序数及全标准参数生成的 $\lambda$ 子集正由这些 $F(f)(q,i)$ 给出。截取 $\mu$ 后属于小段等价于属于 $J_\vartheta$。这里使用[普通段无完整切点](MS_WHOLE_CUT.md)后的参数。若 $M=N_\tau$ 本身为全行，$C_q(\vartheta)$ 来自可接受性，因为 $\vartheta=(\mu^+)^M$。两种情形都有最高点的闭性。

## 2　一次编码把一个初段的输出同时压低

对每个 $\mu<\xi<\vartheta$，在 $J_\vartheta$ 内取表 $\langle f_a:a<\mu\rangle$，枚举 $J_\xi$ 中式 (1) 的全部合法函数。允许重复，空族另算。存在性用 $\mu$ 为 $J_\vartheta$ 的最大基数、可接受性以及所枚举的层为成员。把它们合成 $g:\mu\to\mathcal P(\mu)$，
$$
 g(u)=\{\langle a,i,j\rangle:a,i,j<\mu,\
                  j\in f_a(\langle u,i\rangle)\}.
$$
这是已有表上的有界运算，故 $g\in J_\vartheta$。用式 (1) 在最高点只测一次，得
$$
 Z=F(g)(q)\cap\mu\in J_\vartheta .
$$
形式上有一个附加实参 $i$ 时，令合并函数先投影掉该坐标，再取 $i=0$。因 $\mu$ 以下的数逐个固定且配对封闭，
$$
 F(f_a)(q,i)\cap\mu=\{j<\mu:\langle a,i,j\rangle\in Z\}.
 \tag{2}
$$
取一层含 $Z,\mu$ 及低配对图。其上对全部 $a,i$ 用同一有界分离，下一宏层便已含式 (2) 的所有右端。于是存在 $b(\xi)<\vartheta$，统一容纳式 (1) 中来自 $J_\xi$ 的全部结果。只要求这一层的所有切片分别出现，未要求 $F$ 自身在 $J_\vartheta$ 中。$\vartheta$ 是输入段中的后继基数或其高度，取固定的有限层扩张仍在其下。

## 3　为什么可以迭代这些界

只需 $\operatorname{cf}\vartheta>\omega$。若 $M$ 为全行，$\vartheta$ 是 $W$ 中的真后继基数。事实上 $\mu<\kappa$，$J_\tau\prec J_{\kappa^+}$，故它已经算对 $\mu$ 的后继。下设 $M$ 来自真除子。在 $W$ 中置
$$
 a(\xi)=
 \sup\{F(f)(q,i)+1:
       f\in J_\xi,\ f:\mu\to\mu,\ i<\kappa,\ F(f)(q,i)<\tau\}.
$$
每个 $a(\xi)<\tau$。为此仍将该层的全部 $f$ 编入一张有 $\mu$ 行的函数表，在 $M$ 中用这张表的 $F$ 像，只取原行号 $<\mu$ 和参数 $i<\kappa$ 处的值。该集合在 $M$ 中有大小至多 $\kappa$。若无界，在 $M$ 中用 $J_\tau$ 的小满射和低配对拼成一张 $\kappa\to\tau$ 满射，矛盾。这里即使用 $\tau=\lambda$，也只取严格小于 $\tau$ 的值。

这些界单调且在 $\tau$ 中共尾。给 $\delta<\tau$，由 $N_\tau$ 的健全性用 $\kappa$ 以下有限实参及全标准参数得到 $\delta$。按 [SZ 2.13，第 41–42 页](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=41)，其中高段参数来自小段的参数像，余下的正是 $q$。于是有一张小段中 $\mu\to\mu$ 的函数 $f$ 使 $\delta=F(f)(q,i)$，$i<\kappa$。这张函数在 $J_\vartheta$ 中。故 $a$ 为单调共尾图，特别 $\operatorname{cf}\vartheta=\operatorname{cf}\tau>\omega$。

从任意起点作严格递增列 $\xi_{j+1}>b(\xi_j),\xi_j$，$j<\omega$。其上确界 $\xi_*<\vartheta$。每个 $f\in J_{\xi_*}$ 已在某个 $J_{\xi_j}$，由 §2 全部对应的迹已在 $J_{\xi_{j+1}}$，得 $C_q(\xi_*)$。任意这样的闭点之极限仍闭，证明相同。这样得到 SZ 3.10 的式 (29)，无需先选失败函数再压低。

## 4　插值后哪一段仍闭

把 [SZ 3.10](https://www.math.uci.edu/~mzeman/RESEARCH/sqk.pdf#page=77) 的插值图写作
$$
 M_0\xrightarrow{u}\widetilde M\xrightarrow{e}M ,
$$
其中原来从 $M_0$ 到 $M$ 的图来自初等壳，$u$ 为共尾的粗伪超幂图，$e$ 的临界点是所求较小后继 $\sigma$。给各符号加下标或波浪号表示相应模型中的值。由初等性 $M_0$ 处有共尾多个满足式 (1) 的层号。实际取壳时把 §3 得到的闭点集也作为集合加入。对单个 $\xi$，式 (1) 可写为对每个实际顶行输出 $w$ 作全称检验，输入只在给出的层内取，故为 $\Pi_1$。共尾有界初等图 $u$ 保持该断言。

还需 $u[\vartheta_0]$ 在 $\widetilde\vartheta$ 共尾。这个结论不要求 $\vartheta_0$ 本身是顶行语言中可定义的常元。若 $\gamma<\vartheta_0$，取 $X\in\operatorname{dom}F_0$ 不在 $J_\gamma$，则 $u(X)$ 证明 $u(\gamma)<\widetilde\vartheta$。反向，任给 $\widetilde F(X)=Y$，由共尾性取 $z\in M_0$ 使 $X,Y\in u(z)$。在 $M_0$ 里，所有输入和输出同在 $z$ 中的正例，其输入在某个 $J_\gamma$，$\gamma<\vartheta_0$。理由是用相干性把 $z$ 放到低商的一份常值像层 $j_0(J_\gamma)$ 内。可把 $z$ 先换为传递容器，且 $j_0(J_\gamma)$ 传递。若 $F_0(A)=B\in z$，则 $j_0(A)\in j_0(J_\gamma)$，故 $A\in J_\gamma$。这条关于 $z$ 的断言只用有界量词，送出便知 $X\in J_{u(\gamma)}$。因此 $u$ 在输入段上确实共尾。

由上述共尾性和闭点的极限闭性得到 $C_{\widetilde q}(\widetilde\vartheta)$。[原鼠凝聚篇](MS_PROTO_CONDENSATION.md)已经将 $\widetilde M$ 认作 $N_\sigma(\mu,\widetilde q)$，故这正是该除子的强性。此处顺序也可反过来，闭点计算只用相干性。

## 5　有界初段的并与直极限

对趋向 $\sigma$ 的一列合格行，按[宽度一篇 §2](MS_WIDTH_ONE.md)的因子图取直极限。用共同目标排除不良基，所得结构和参数由 SZ 3.11 的生成及见证计算给出。验证式 (1) 时，取极限顶行的某个测试 $f$ 和它的函数像。它们及有序对属于顶谓词的事实可一起放到同一站，因为这是有限元原子事实。固定 $\xi<\mu$，各站的图固定 $\mu$ 及以下的点，将参数送到极限参数，故极限处的 $F(f)(q,\xi)\cap\mu$ 正是该站的原迹。该站的输入层在极限输入层内，理由是对其每个真层界取一个越界的已定义输入再送出。于是这份迹仍属于极限输入层。对所有 $f,\xi$ 得强性，不需要各站预先选择同一个上界函数 $b$。

至此得到的是允许沿用目标参数的闭无界子集。判定较低行自己的首选参数最终是否相同，还要在[宽度一篇 §3](MS_WIDTH_ONE.md)排除更优的强除子。
