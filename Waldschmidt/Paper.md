# A sharp big-height bound for the naive Waldschmidt constant

*AI-assisted research draft, 13 December 2026. See the [formalization guide](Bridge.md) for the scope of the Lean proofs. Independent review is welcome.*

**Abstract.** We prove Conjecture 4.24 of Camarneiro, Drabkin, Fragoso, Frendreiss, Hoffman, Seceleanu, Tang and Yang. Among monomial ideals of given initial degree $a$ and big height $e$, the naive Waldschmidt constant is minimized by the $a$-th power of a coordinate prime of height $e$. The proof uses a finite selection of quotients and yields a bound at every order of the irreducible-power filtration.

## 1. Statement

Let $I\subseteq R=K[x_1,\ldots,x_N]$ be a nonzero proper monomial ideal over a field. Write $a=\alpha(I)$ for its initial degree and $e$ for the largest height of an associated prime of $R/I$. Fix its irredundant irreducible decomposition
$$
I=\bigcap_\nu Q_\nu,\qquad Q_\nu=(x_i^{w_{\nu i}}:i\in F_\nu).
$$
The exponents are positive integers, and $|F_\nu|\le e$ since each radical is an associated prime. Following [1, Definition 4.4], put
$$
I^{\{m\}}=\bigcap_\nu Q_\nu^m,\qquad
\widetilde\alpha(I)=\lim_{m\to\infty}\frac{\alpha(I^{\{m\}})}m.
$$
The limit exists by subadditivity. In this definition one takes powers before intersecting components with a common radical.

Camarneiro et al. [1, Conjecture 4.24] asked whether $\widetilde\alpha(I)\ge\lceil a/e\rceil$. Their Theorem 4.29 gives a bound in terms of $N$ and proves the conjecture when $e=N$. We obtain the optimal bound for every $e\le N$.

**Theorem.** Write $a-1=ke+r$ with $0\le r<e$, and set
$$
H=\frac{e(k+1)(k+2)}{e(k+2)-r}
=\frac{e}{(e-r)/(k+1)+r/(k+2)}.
$$
Then
$$
\alpha(I^{\{m\}})\ge\lceil mH\rceil\quad (m\ge1),\qquad
\widetilde\alpha(I)\ge H\ge k+1=\left\lceil\frac ae\right\rceil.
$$
In particular $H> k+1$ for $r>0$. For each fixed triple $N,e,a$, the ideal $(x_1,\ldots,x_e)^a$ in $R$ has naive Waldschmidt constant $H$ and attains equality in the finite-order estimate for infinitely many $m$.

## 2. A selection lemma

**Lemma.** Let $d=ke+r\ge1$, $0\le r<e\le N$, and let $H$ be as in the theorem. For every $z\in\mathbb R_{\ge0}^N$, there is a vector $\beta\in\mathbb Z_{\ge0}^N$ with coordinate sum $d$ such that
$$
H\sum_{i\in F}\frac{z_i}{\beta_i+1}\le\sum_{i=1}^N z_i
\tag{1}
$$
simultaneously for all $F\subseteq[N]$ of size at most $e$.

**Proof.** Put $\rho=r/e$ and $D=k+2-\rho$. For each $i$ form the row
$$
\frac{z_i}{1},\ldots,\frac{z_i}{k},\frac{z_i}{D}.
$$
If $k=0$, retain only the last term. Select the $d$ largest entries of the entire array, breaking ties within a row from left to right. The array has $N(k+1)\ge d$ entries. The selection in each row is a prefix because $D>k+1$. Write $\beta_i$ for its length and $\tau$ for the smallest selected entry. Each selected denominator is at least its position in the row, so
$$
z_i\ge\tau\beta_i.\tag{2}
$$
Let $v_i=z_i/(\beta_i+1)$. We claim that
$$
(H-1-\beta_i)v_i\le (k+\rho-\beta_i)\tau.\tag{3}
$$

* If $\beta_i<k$, the next entry $v_i$ was not selected, so $v_i\le\tau$. Use $k+1\le H\le k+1+\rho$.
* If $\beta_i=k$, the unselected last entry gives $v_i\le D\tau/(k+1)$. Now $H-k-1=(k+1)\rho/D$.
* If $\beta_i=k+1$, the selected last entry gives $v_i\ge D\tau/(k+2)$. Here $H-k-2=-(k+2)(1-\rho)/D$ is negative, giving the required direction.

Summing (3) over $F$ and using $(\beta_i+1)v_i=z_i$ yields
$$
\begin{aligned}
H\sum_{i\in F}v_i
&\le\sum_{i\in F} z_i+
\tau\left(|F|(k+\rho)-\sum_{i\in F}\beta_i\right)\\
&\le\sum_{i\in F} z_i+\tau\sum_{i\notin F}\beta_i
\le\sum_i z_i.
\end{aligned}
$$
The last two inequalities follow from $|F|(k+\rho)\le d$ and (2). $\square$

## 3. Proof of the theorem

Take $x^u\in I^{\{m\}}$. For $a=1$ we have $H=1$ and every monomial of $Q_\nu^m$ has degree at least $m$. Suppose $d=a-1\ge1$, and apply the lemma to $z=u$. Since the degree of $x^\beta$ is less than $a$, some $Q_\nu$ omits $x^\beta$. Write $F=F_\nu$. Then $w_{\nu i}\ge\beta_i+1$ for every $i\in F$. Membership of $x^u$ in $Q_\nu^m$ and (1) give
$$
m\le \sum_{i\in F}\left\lfloor\frac{u_i}{w_{\nu i}}\right\rfloor
\le \sum_{i\in F}\frac{u_i}{\beta_i+1}
\le\frac{\sum_i u_i}{H}.
$$
The first sum counts the available copies of the pure power generators. Integrality of the degree proves the finite-order estimate, and the asymptotic statement follows on taking limits.

For sharpness, let $J=(x_1,\ldots,x_e)^a$. Its irredundant irreducible decomposition is
$$
J=\bigcap_{\substack{\gamma\in\mathbb Z_{\ge0}^e\\\sum_i\gamma_i=a-1}}
(x_1^{\gamma_1+1},\ldots,x_e^{\gamma_e+1}).
$$
Indeed, any monomial of degree at most $a-1$ in the first $e$ variables has its exponent vector dominated by some such $\gamma$, and the other monomials lie in every displayed component. Each $x^\gamma$ is excluded by its own component only. This gives initial degree $a$ and big height $e$.

For positive integers of fixed sum, transferring one unit from a larger entry to a smaller one decreases the sum of the reciprocals whenever the two differ by at least two. Thus
$$
\min_{\sum_i\gamma_i=a-1}\sum_{i=1}^e\frac{1}{\gamma_i+1}
=\frac{e-r}{k+1}+\frac{r}{k+2}=\frac eH.
$$
Let $L$ be any positive common multiple of $1,\ldots,a$, and let $M=Le/H$, a positive integer. The monomial $\prod_{i=1}^e x_i^L$ contains at least $M$ copies of the pure power generators of each component, so it belongs to $J^{\{M\}}$. Its degree is $Le=MH$. Varying $L$ proves both sharpness claims. $\square$

**Remark.** The usual Waldschmidt constant of $J$ is $a$, since its symbolic and ordinary powers agree. The sharpness claim above concerns the naive constant. By [1, Proposition 4.8], the same lower estimate holds for the usual Waldschmidt constant, without a corresponding claim of optimality.

## Reference

[1] J. Camarneiro, B. Drabkin, D. Fragoso, W. Frendreiss, D. Hoffman, A. Seceleanu, T. Tang and S. Yang. [Convex bodies and asymptotic invariants for powers of monomial ideals](https://arxiv.org/pdf/2101.04008). *Journal of Pure and Applied Algebra* 226 (2022), no. 10, 107089. [DOI](https://doi.org/10.1016/j.jpaa.2022.107089). Numbering follows arXiv:2101.04008v2.
