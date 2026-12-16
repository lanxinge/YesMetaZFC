# 从高处的壳得到可数坐标上的认证

[单步改选篇式 (4)–(5)](MS_CHANG_TRACE.md) 同时使用两种信息。扩张子要正确读取有限坐标的测度测试，改选后的低段又要认出带任意实数参数的 Chang 层存在断言。第二种用途包括改选**以后**才选出的理论实数。逐个实数各取一张图不足以反向传递该理论。

以下采用 [JS 4.17–19](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=13) 和 [Jensen–Schimmerling–Schindler–Steel，Stacking mice 2.5–6](https://www.math.cmu.edu/~eschimme/papers/54.pdf#page=7) 的思路。只处理这里实际要用的高处壳。另一个来源是 [JS 4.31](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=20) 的厚壳，见[平稳集上的取表](MS_STATIONARY_CERTIFICATE.md)。两种证明均使用 MS 索引。

## 1　实际要搬运的表

设 $F$ 是活动前鼠 $M$ 的短扩张子，$d=\operatorname{crit}F$，$v=\nu(F)$，$\ell=\operatorname{lh}(F)$。按 [JS 4.5 之后对 $\Phi(T)$ 的规定](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf#page=9)，取
$$
 b=\ell\quad\text{若为第二型},\qquad b=v\quad\text{若为第一或第三型}.
$$
将 $M$ 的被动层及其内部序列在 $z$ 的限制记为 $Z_z$。$C_{z,\gamma}$ 是在 $Z_z$ 上作到 $\gamma$ 的 Chang 层，含层级谓词，见[单步篇 §1](MS_CHANG_TRACE.md)。取极限上界或全类时仍用同一语言。

取任意可数 $u\subseteq b$ 及可数多张 $M$ 的低表 $X_n\subseteq[d]^{m_n}$。把 $u$ 单射枚举为 $p:I\to u$，$I\subseteq\omega$。所需的图为严格递增的 $g:u\to d$，固定 $u\cap d$，并满足
$$
 \forall n\ \forall a\in[u]^{m_n}\quad
      a\in F(X_n)\ \longleftrightarrow\ g[a]\in X_n .
 \tag{1}
$$
这里按升序读有限坐标。对 $s\subseteq I$ 记 $z_s=\sup p[s]$，$\bar z_s=\sup gp[s]$。还要求对每个实数 $r$、每个 $\Sigma_1$ 公式及每个这样的 $s$ 同时成立
$$
 C_{z_s,\infty}\models\varphi(r,s,p)
 \quad\Longleftrightarrow\quad
 C_{\bar z_s,d}\models\varphi(r,s,gp).
 \tag{2}
$$
有限列、子列的标号、重排和实数列均可并入一个实数。特别地，取 $s$ 为某一旧交换界以前的位置，便得到该旧项的存在断言。一个 $s$ 只指定**底层**，参数中仍可使用整个 $p$。在规定层中用可数序数集和有限的编码运算还原 $p$，各层号在所用上界以下。这避免了只保留最末底层的真值以后，再企图在一种 Chang 语言中无界地计算另一种语言的真值。

## 2　为什么可以把无穷高度收到一个固定序数

设 $\Omega$ 正则不可数且对每个 $\alpha<\Omega$ 有 $|\alpha|^\omega<\Omega$。固定 $z<\Omega$，底层 $Z_z$ 遗传大小小于 $\Omega$，所用参数为实数及可数列，取值在 $\Omega$ 以下。则式 (2) 左端的 $\infty$ 可换成 $\Omega$。

向上用端延伸。反向在足够高的 $H_\Xi$ 取一个大小小于 $\Omega$、对可数列闭合的初等壳，含给定的见证、完整的有关层级历史，逐点含底层的传递闭包和参数的传递闭包。为此从覆盖这些小集合的无限大小 $\lambda<\Omega$ 开始，用 $\lambda^\omega<\Omega$ 作统一大小界，交替取壳和补序列，作 $\omega_1$ 步并。所用 $\Omega>\omega_1$ 由大小条件保证。

沿壳内的历史逐层坍塌。底层不变。可定义子集由上一层的相对满足关系和有限参数给出，坍塌前后互相取得。新添的可数序数集向下由其枚举逐项得到，反向将枚举逐项抬起，由闭包它就在壳内。极限处每个壳内成员都属于某个壳内较早层。故坍塌后的历史恰是同一底层上的实际 Chang 层级，长度小于 $\Omega$。有界的见证检验和层级谓词的限制都保留，所以所求 $\Sigma_1$ 真值已经在 $\Omega$ 以前出现。

同一证明可在反射背景内进行。跨背景比较一个**有界**截面时，用的是两边同一个底层，并且每个相关序数的可数子集相同。此处不需要两个背景的全部幂集相同。

## 3　先证明哪些实数集合真的在源中

用本题的一张壳图
$$
 \pi:H\to H_\Xi,\qquad \operatorname{crit}\pi=d,\quad
 \pi(d)=\Omega,\qquad {}^\omega H\subseteq H ,
$$
其中 $H$ 传递，$\Xi>\Omega$ 足够大，$\Omega$ 如 §2。先证明下述具体计算。假设 $2^{\mathfrak c}<\Omega$，则
$$
 \mathcal P(\mathbb R)\in H,\qquad
 \pi(T)=T\quad(T\subseteq\mathbb R).
 \tag{3}
$$
这里的幂集是真实幂集。对本题采用的 $\Omega=\mu^+$，$\mu$ 是高于连续统的强极限。为证明较高处的奇异强极限定理而另取工作高度时，也可使其大于 $2^{\mathfrak c}$。

先由可数闭包得两边实数相同，逐一被固定。在 $H_\Xi$ 内取 $\mathcal P(\mathbb R)$ 的最小基数。它小于 $\Omega$，由初等性，$H$ 中相应的基数 $\delta$ 严格小于 $d$。在 $H$ 中取相应满射 $f:\delta\to\mathcal P(\mathbb R)^H$。因为 $\pi(\delta)=\delta$，$\pi(f)$ 的值全是旧值的像。每个旧实数集合被固定，因为两边逐点拥有相同实数。$\pi(f)$ 却枚举了真正的全部实数集合，得式 (3)。可数闭包本身只完成了关于实数的第一步。

下面只用式 (3) 保证一张表属于 $H$ 并被固定。若仅对此表已知这两项，就不需要对全部实数幂集作上述估计。

## 4　第二型为何能用到整个平凡补全

设 $M\parallel(d^+)^M$ 带序列的码在 $H$ 中，$F\upharpoonright v$ 是由 $\pi$ 在这个低段上导出的扩张子。记 $A=M\parallel d$。先证明对一切 $\xi<b$，
$$
 \xi\text{ 可以按原序数作 }\pi\text{ 一侧的支撑},\qquad
 \pi(A)\parallel b=M\parallel b .
 \tag{4}
$$
第一项的意思是扩张子测试 $(1)$ 在改选前可以写成 $a\in\pi(X_n)$，没有将 $\xi$ 再换成别的种子。

取 $B=M\parallel(d^+)^M$。对在 $B$ 中的函数考虑因子图
$$
 k:\operatorname{Ult}_0(B,F\upharpoonright v)\longrightarrow\pi(B),
 \qquad [a,f]\longmapsto\pi(f)(a).
$$
有限次坐标投影和测试给出良定义、保隶属及良基性。所用判定表都在 $B$ 中。与用整个 $M$ 作的超幂相比，$i_F(d)$ 以下的序数以及 $i_F(A)$ 中的元素均已在这个低商中给出，因为值可以逐点限制到 $d$ 或 $J_d$，这类函数的图都在 $J_{(d^+)^M}$。此处用可接受性且按有限元数分别作限制。故低商的这一段与原超幂相同。

$k$ 固定 $v$ 以下每个序数。若为第二型，$v$ 是后继序数，故 $k(v)=v$。又 $\ell=(v^+)^{\operatorname{Ult}}$，每个 $v<\xi<\ell$ 都在该超幂中有从 $v$ 出发的满射。图在 $i_F(d)$ 以前的低段中，因为 $\ell\le i_F(d)$ 是基数。将其经 $k$ 送出，定义域逐点固定，故 $k[\xi]=k(\xi)$，从而 $k(\xi)=\xi$。这说明整个 $b$ 以前的坐标都固定，包含第二型的补全部分。第一、三型未用到 $k(v)=v$。

由 [Steel 2.4 的相干性和索引公式](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=10)，$i_F(A)$ 在 $\ell$ 以下与 $M$ 相同。把各个 $\xi<b$ 及该处序列行沿 $k$ 搬运，由低层的规范编号及固定序数得到逐层一致。取并得式 (4)。对任一低表 $X$，有 $k(i_F(X))=\pi(X)$，于是式 (1) 左侧恰为 $a\in\pi(X_n)$。这里真正用的是平凡补全由同一超幂图导出。

## 5　只反射一张存在证书

在 $V$ 中固定 §1 的 $p,\langle X_n\rangle$，把下列资料编码为一个实数和一份实数集合 $T$。

1. $I$ 及其由 $p$ 抽回的次序，所有 $a\in[p[I]]^{m_n}$ 的测度判定，有限坐标用编号代替。
2. 所有 $(\ulcorner\varphi\urcorner,r,s)$ 使式 (2) 左端成立。由 §2 可用 $C_{z_s,\Omega}$ 计算。

在 $H$ 中有全部 $X_n$ 和它们的序列，因 $B\in H$ 且 $H$ 对可数列闭合。另把 $p(i)<d$ 的那些 $i$ 和相应的值作一张表，也在 $H$ 中，且逐项固定。式 (3) 处理 $T$。没有要求 $p\in H$。

在 $H_\Xi$ 中写一个存在式，求 $w:I\to\Omega$，具有指定次序，在低坐标取指定值，关于 $\pi(X_n)$ 实现第 1 项全部正负判定，且以 $\pi(A)$ 的相应限制为底、以 $\Omega$ 为计算高度，对第 2 项**逐个实数检验等价**。真实的 $p$ 由式 (4) 见证这个存在式。$\sup p[s]<\Omega$ 来自正则性。用到的 Chang 历史和集合满足关系都只有遗传大小至多 $\Omega$，在 $H_\Xi$ 中可计算。

由 $\pi$ 的初等性，在 $H$ 中得到同一个存在式的见证 $w:I\to d$。其表现在是 $X_n$，底为 $A$ 的相应限制，计算高度是 $d$。$H$ 认为 $d$ 正则不可数，故每个 $\sup w[s]<d$。$H$ 对可数序列闭合，因而其中的 Chang 递归到 $d$ 为止与外部逐层相同。令 $g(p(i))=w(i)$ 就得到式 (1)–(2)。

**对于截到 $d$ 的反向读取。** 已有上述认证的行，对 $d$ 以下的任意可数坐标再作一次选择，低坐标被强制固定。于是式 (2) 在这些坐标上还给出 $C_{\bar z_s,d}$ 与 $C_{\bar z_s,\infty}$ 对所问公式的等价。故[第二种单步改选](MS_CHANG_TRACE.md)在取得新的理论实数之后仍可以反向传递。该论证只在原可数资料所属的背景中用认证，不在新加实数的强迫扩张中重新假定旧行对新实数仍有此性质。
