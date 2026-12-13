# 朴素 Waldschmidt 常数对大高度的最优下界

**研究草稿 · 2026 年 12 月 13 日**

本文证明 Camarneiro 等人 2021 年提出、2022 年发表的猜想 4.24，并给出一个更强的最优估计。关键步骤是一项有限的分数排序。给定初始次数和大高度，所得下界不依赖于环境变量数，对每一组参数均可达到。

## 1. 猜想与精确结果

令 $I\subset K[x_1,\ldots,x_N]$ 为任意域上的非零真单项式理想，初始次数为 $a=\alpha(I)$，大高度为
$$
e=\max\{\operatorname{ht}P:P\in\operatorname{Ass}(R/I)\}.
$$
取不可删减的不可约分解
$$
I=\bigcap_{\nu=1}^s Q_\nu,\qquad
Q_\nu=(x_i^{w_{\nu i}}:i\in F_\nu),
\qquad w_{\nu i}\in\mathbb Z_{>0}.
$$
每个分量的根都是关联素理想，故 $|F_\nu|\le e$。若多个分量有相同的根，将它们合并可得到极小准素分解。本文保留每一个不可约分量，使用 [1, 定义 4.4] 的朴素 Waldschmidt 常数
$$
I^{\{m\}}=\bigcap_\nu Q_\nu^m,\qquad
\widetilde\alpha(I)=\lim_{m\to\infty}\frac{\alpha(I^{\{m\}})}m.
$$
该极限等于下确界，因为 $\{I^{\{m\}}\}$ 为分次族。取不可约分量幂的交，与先将同根分量合并再取幂，通常会给出不同的理想。特别地，取等例子将体现这一区别。

文献 [1] 第 20 页的猜想 4.24 断言
$$
\widetilde\alpha(I)\ge\left\lfloor\frac{a+e-1}{e}\right\rfloor
=\left\lceil\frac ae\right\rceil.
$$

**定理。** 写 $a-1=ke+r$，$0\le r<e$。令
$$
H=\frac{e(k+1)(k+2)}{e(k+2)-r}
=\frac e{(e-r)/(k+1)+r/(k+2)}.
$$
则对所有 $m\ge1$，
$$
\alpha(I^{\{m\}})\ge\lceil mH\rceil,\qquad
\widetilde\alpha(I)\ge H\ge k+1=\left\lceil\frac ae\right\rceil .
\tag{1}
$$
当 $r>0$ 时，$H>k+1$。固定 $N\ge e\ge1$ 和 $a\ge1$，在这三项参数下 $\widetilde\alpha$ 的最小值恰为 $H$，由 $(x_1,\ldots,x_e)^a$ 在 $N$ 个变量的环中达到。这个理想还在无穷多个阶数达到 (1) 中的有限阶不等式。

文献 [1] 第 21 页定理 4.29 的下界以 $N$ 为分母参数，并在 $e=N$ 时确立了猜想。这里直接使用 $e$ 处理任意 $N\ge e$。

## 2. 有限分配引理

**引理。** 设 $N\ge e\ge1$，$d=ke+r\ge1$，$0\le r<e$，且 $H$ 如上。对任意非负实数向量 $z=(z_1,\ldots,z_N)$，存在 $\beta\in\mathbb N^N$ 满足 $\sum_i\beta_i=d$，并且同时对每个至多包含 $e$ 个指标的集合 $F$，
$$
H\sum_{i\in F}\frac{z_i}{\beta_i+1}\le\sum_{i=1}^N z_i.
\tag{2}
$$

**证明。** 置 $\rho=r/e$、$D=k+2-\rho$。对每个指标 $i$，列出 $k+1$ 个分数
$$
\frac{z_i}{1},\ \frac{z_i}{2},\ldots,\frac{z_i}{k},\ \frac{z_i}{D}.
$$
若 $k=0$，每个指标只有最后一个分数。因 $D>k+1$，每一行非增。从全部 $N(k+1)$ 项中选出最大的 $d$ 项，同一行内遇到平局时左边的项优先。令 $\beta_i$ 为第 $i$ 行被选中的项数，$\tau$ 为入选项的最小值。每一行入选的项恰为一个前缀。由于最后一项的分母也不小于其序号，有
$$
z_i\ge\tau\beta_i \quad\text{对所有 }i.
\tag{3}
$$

记 $v_i=z_i/(\beta_i+1)$。我们证明
$$
(H-1-\beta_i)v_i\le (k+\rho-\beta_i)\tau .
\tag{4}
$$

* 若 $\beta_i<k$，则下一项 $v_i$ 未被选中，所以 $v_i\le\tau$。又 $k+1\le H\le k+1+\rho$，得 (4)。
* 若 $\beta_i=k$，则 $z_i/D\le\tau$，故 $v_i\le D\tau/(k+1)$。利用 $H-k-1=(k+1)\rho/D$ 得 (4)。
* 若 $\beta_i=k+1$，则 $z_i/D\ge\tau$，故 $v_i\ge D\tau/(k+2)$。此时 $H-k-2=-(k+2)(1-\rho)/D<0$，乘以负数后得到所需方向。

将 (4) 对 $F$ 求和，注意 $(\beta_i+1)v_i=z_i$，得到
$$
\begin{aligned}
H\sum_{i\in F}v_i
&\le \sum_{i\in F}z_i+
\tau\left(|F|(k+\rho)-\sum_{i\in F}\beta_i\right)\\
&\le \sum_{i\in F}z_i+\tau\sum_{i\notin F}\beta_i
\le \sum_i z_i.
\end{aligned}
$$
第二步用到 $|F|(k+\rho)\le e(k+\rho)=d$，最后一步用到 (3)。证毕。

## 3. 定理的证明

任取 $x^u\in I^{\{m\}}$。若 $a=1$，则 $H=1$，每个 $Q_\nu^m$ 的单项式总次数至少为 $m$，结论直接成立。以下设 $d=a-1\ge1$，对 $z=u$ 使用引理。由 $\deg x^\beta=d<a$，有 $x^\beta\notin I$。因而存在 $\nu$ 使得 $x^\beta\notin Q_\nu$。写 $F=F_\nu$，对每个 $i\in F$ 有 $w_{\nu i}\ge\beta_i+1$。

另一方面，$x^u\in Q_\nu^m$，其中每个纯幂生成元能取的最多份数为 $\lfloor u_i/w_{\nu i}\rfloor$。因此
$$
m\le\sum_{i\in F}\left\lfloor\frac{u_i}{w_{\nu i}}\right\rfloor
\le\sum_{i\in F}\frac{u_i}{\beta_i+1}
\le\frac{\sum_i u_i}{H}.
$$
总次数为整数，故 $\deg x^u\ge\lceil mH\rceil$。取最小值再取极限即得 (1)。

取 $J=(x_1,\ldots,x_e)^a$。其不可删减的不可约分解为
$$
J=\bigcap_{\gamma\in\mathbb N^e,\ \sum_i\gamma_i=a-1}
(x_1^{\gamma_1+1},\ldots,x_e^{\gamma_e+1}).
$$
若前 $e$ 个变量的总次数不超过 $a-1$，把指数补足至某个 $\gamma$ 即找到不含它的分量。若总次数至少为 $a$，对每个 $\gamma$ 都有某个指数超过 $\gamma_i$。单项式 $x^\gamma$ 只被自己的分量排除，所以分解不可删减。这里 $\alpha(J)=a$，大高度为 $e$。

对总和固定的正整数 $w_1,\ldots,w_e$，若两项相差至少 2，从较大项移一单位至较小项使倒数和严格减小。于是
$$
\min_{\sum\gamma_i=a-1}\sum_{i=1}^e\frac1{\gamma_i+1}
=\frac{e-r}{k+1}+\frac r{k+2}=\frac eH.
$$
令 $L$ 为 $1,\ldots,a$ 的任意正公倍数，$M=Le/H$ 为正整数。由于所有分量中的幂次都整除 $L$，单项式 $\prod_{i=1}^e x_i^L$ 在每个分量中至少含有 $M$ 个纯幂生成元的乘积，因而属于 $J^{\{M\}}$。它的次数为 $Le=MH$。让 $L$ 遍历所有正公倍数便得到无穷多个取等阶数。证毕。

这里 $\widehat\alpha(J)=a$，因为 $J$ 的普通幂和符号幂相同。故以上取等结论针对朴素 Waldschmidt 常数。对于通常的 Waldschmidt 常数，文献 [1, 命题 4.8] 给出 $\widehat\alpha(I)\ge\widetilde\alpha(I)$，所以 (1) 也给出下界，但未说明它对通常的常数最优。

## 文献

[1] J. Camarneiro, B. Drabkin, D. Fragoso, W. Frendreiss, D. Hoffman, A. Seceleanu, T. Tang and S. Yang, [Convex bodies and asymptotic invariants for powers of monomial ideals](https://arxiv.org/pdf/2101.04008), *Journal of Pure and Applied Algebra* 226 (2022), no. 10, 107089. [DOI](https://doi.org/10.1016/j.jpaa.2022.107089)。本文编号采用 arXiv:2101.04008v2。


## 与 Lean 取等证书的对应

令 $L=(k+1)(k+2)$，$M=e(k+2)-r$，每个变量指数均取 $L$。每一行由总和 $ek+r$ 的 $\gamma$ 给出，生成元指数是 $\gamma_i+1$。分配 $u_i=\max(0,2k+2-\gamma_i)$，则 $\sum_i u_i\ge M$，且 $u_i(\gamma_i+1)\le L$，因为 $(\gamma_i-k)(\gamma_i-k-1)\ge0$。于是次数 $eL=HM$ 即取等。增加不出现在理想中的自由变量不会改变最小总次数，该环论说明没有额外形式化。

[配套项目说明](../README.md) 解释编码、审计范围和复现命令。
