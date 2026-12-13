# From monomial ideals to the Lean statements

**Scope.** This note explains how the theorems in the namespace `NaiveWald` apply to [Camarneiro et al., arXiv:2101.04008v2](https://arxiv.org/abs/2101.04008v2), Conjecture 4.24. Lean verifies the finite exponent model, its lower bounds and an extremal family. The interpretation in polynomial rings and the passage from an infimum to a limit are justified below on paper. This AI-assisted research draft was prepared with OpenAI ChatGPT/Codex. It has not been peer reviewed and makes no priority claim.

## 1. Which rows to use

Let $I$ be a nonzero proper monomial ideal in $R=K[x_1,\ldots,x_N]$ over a field. Use the unique irredundant decomposition into irreducible monomial ideals from [§2, pp. 3–4](https://arxiv.org/pdf/2101.04008#page=3),

$$
I=\bigcap_{q\in Q} J_q,\qquad J_q=(x_i^{w_{qi}}:i\in F_q).
$$

Here $Q$ is a finite nonempty index set. Every $F_q$ is nonempty, each $w_{qi}$ on $F_q$ is a positive integer and weights outside $F_q$ are irrelevant. Relabel the variables by `Fin N`. Keep separate rows even if their supports agree. [Definition 2.5](https://arxiv.org/pdf/2101.04008#page=5) takes $I^{\{m\}}=\bigcap_q J_q^m$.

**Height.** Write $P_q=(x_i:i\in F_q)$. The associated primes of $R/I$ are precisely the distinct $P_q$, including embedded primes. Here is a direct check of [the height convention on p. 14](https://arxiv.org/pdf/2101.04008#page=14).

* Each $J_q$ is $P_q$-primary. In $R/J_q$ the monomials in the supported variables with each exponent below its cutoff form a free basis over the polynomial ring in the remaining variables. A polynomial outside $P_q$ has nonzero constant part in the supported variables. Multiplication by it is injective, by looking at the lowest total supported degree of any nonzero class. The radical is $P_q$.
* Irredundancy gives a monomial in every other row ideal but outside $J_q$. Raise its exponents on $F_q$ to $w_{qi}-1$, obtaining a monomial $v$. It remains in every other row ideal, and $(I:v)=(J_q:v)=P_q$. Thus each $P_q$ is associated.
* Conversely a prime $(I:f)$ is the finite intersection of the ideals $(J_q:f)$. A prime equal to a finite intersection of ideals must equal one of them, since the product lies in the intersection. Each proper $(J_q:f)$ has radical $P_q$ by primariness.

The height of $P_q$ is $|F_q|$. Hence `height F` gives $e=\operatorname{big-height}(I)$ and $1\le e\le N$. Lean allows more general finite row systems. To identify its maximum support size with big height, we use the irredundant rows above.

## 2. Membership and initial degrees

For $z\in\mathbb N^N$, `contains F w z` means $x^z\in I$. For $m\ge1$, `containsPower F w m z` means that **for each row separately** there are integers $u_i\ge0$ with

$$
\sum_{i\in F_q}u_i\ge m,\qquad u_i w_{qi}\le z_i\quad(i\in F_q).
$$

The $u_i$ count copies of the pure power generators whose product divides $x^z$. Discarding any excess copies leaves exactly $m$ of them. Conversely, divisibility by a product of $m$ generators gives such counts. Thus `containsPower` is equivalent to $x^z\in I^{\{m\}}$. The theorem `containsPower_one` checks the order-one case within the model.

A monomial ideal contains a polynomial exactly when it contains every monomial with nonzero coefficient in that polynomial. Therefore `initial F w` is $a=\alpha(I)$ and, writing $b_m=\alpha(I^{\{m\}})$, the definition `constant F w` yields

$$
\inf_{m\ge1}\inf_{x^z\in I^{\{m\}}}\frac{\sum_i z_i}{m}
=\inf_{m\ge1}\frac{b_m}{m}
=\lim_{m\to\infty}\frac{b_m}{m}
=\widetilde\alpha(I).
$$

Indeed $I^m\subseteq I^{\{m\}}$ ensures nonemptiness, and multiplying minimizing monomials gives $b_{m+n}\le b_m+b_n$. The limit equality is Fekete's lemma, as in [§4, pp. 11–12](https://arxiv.org/pdf/2101.04008#page=11). This is the naive Waldschmidt constant of Definition 4.4. The usual symbolic-power constant uses a different filtration.

## 3. What the checked bounds imply

Write $a-1=ek+r$, $0\le r<e$, and $H=e(k+1)(k+2)/(e(k+2)-r)$. The theorem `pure_powers` gives $\sum_i z_i\ge mH$ for every admissible exponent vector. Its initial-degree premise follows because each monomial of degree below $a$ misses a row. Taking the minimum gives $b_m\ge\lceil mH\rceil$ by integrality. The theorem `constant_bounds` computes the parameters directly from the rows and proves both bounds. The division by $e$ in its second bound occurs in the natural numbers, before the cast to the reals. Thus

$$
\widetilde\alpha(I)\ge H\ge k+1
=\left\lfloor\frac{a+e-1}{e}\right\rfloor
=\left\lceil\frac ae\right\rceil.
$$

This proves [Conjecture 4.24, p. 20](https://arxiv.org/pdf/2101.04008#page=20) with the stronger rational estimate. The original paper computes the maximal-ideal example in Theorem 4.22 and gives the ambient-variable bound in Theorem 4.29.

**Sharpness.** In $e$ variables take all $\gamma\in\mathbb N^e$ with $\sum_i\gamma_i=a-1$ and use full supports with weights $\gamma_i+1$. The statements `row_description`, `irredundant`, `row_initial` and `row_height` identify the row model of $(x_1,\ldots,x_e)^a$. Then `certificate` and `exact_constant` give equality at order $M=e(k+2)-r$ and for the infimum. Raising the certificate to its $t$-th power gives equality at $tM$ for every integer $t\ge1$. For $N>e$, the extra variables never occur in the rows. Setting their exponents to zero preserves membership and weakly decreases degree. All minima and the height therefore remain the same. These last two extensions are paper arguments.

## 中文摘要

按原文定义 2.5，先对不可删减分解中的每个不可约单项式分量取幂，再求交。同根分量须分别保留。每行的支集决定其根素理想，上面的冒号理想论证表明最大支集大小就是包含嵌入素理想在内的大高度。对每一行分别计算能整除给定单项式的纯幂生成元份数，便得到 `containsPower` 的条件。最小总次数给出初始次数，次可加性把次数比的下确界转为定义 4.4 中的极限。

Lean 证明了指数模型的有限阶估计、渐近下界和取等构造。环论解释、极限等式、增加自由变量及把证书提升至倍数阶的步骤由本文给出自然语言证明。猜想 4.24 讨论朴素 Waldschmidt 常数，通常符号幂常数的取等问题须另行研究。此稿有 OpenAI ChatGPT/Codex 深度参与，尚待同行复核。
