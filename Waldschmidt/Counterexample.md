# A 34-variable counterexample to Question 4.14 of Basak, Bijender and Kumar

*AI-assisted research draft for independent review. The proof is mathematical, with a separate finite check in Python. It has not been formalized in Lean or peer reviewed. No priority or minimality claim is made.*

## Statement

[Basak, Bijender and Kumar, Question 4.14, p. 16](https://borowiecki.dev/pdf/2611.19424#page=16) ask whether every monomial ideal of big-height $e$ satisfies

$$
\widehat\alpha(I)\ge \frac{\alpha(I)+e-1}{e+1}.
$$

Here $\alpha$ is the least degree of a nonzero homogeneous element, $e$ is the maximum height of an associated prime of $S/I$, and we use the usual symbolic powers

$$
I^{(m)}=\bigcap_{P\in\operatorname{Ass}_S(S/I)}(I^m S_P\cap S),
\qquad
\widehat\alpha(I)=\inf_{m\ge1}\frac{\alpha(I^{(m)})}{m}.
$$

The infimum equals the limit by subadditivity. We construct an ideal over every field with

$$
e=21,\quad \alpha(I)=5,\qquad
\widehat\alpha(I)=\frac{17}{15}<\frac{25}{22}.
$$

The gap is $1/330$. The example has minimum generator exponent $1$ among its irreducible components, so the sufficient condition $w_0\ge e-1$ in Corollary 4.13 of the same paper does not apply.

## Construction

Let $X=\{1,\ldots,17\}$ and $S=K[x_1,\ldots,x_{17},y_1,\ldots,y_{17}]$ with the standard grading. For each $r=0,1,2$, choose disjoint $R,B\subseteq X$ of sizes $r$ and $4-2r$, respectively. Put $A=X\setminus(R\cup B)$. Assign a label $T=T_{R,B}\subseteq X$ as follows.

| $r$ | Choice of $T$ | Number of pairs $(R,B)$ |
|---:|---|---:|
| 0 | $B$ | $\binom{17}{4}=2380$ |
| 1 | For fixed $R$, match the 120 pairs $B\subseteq X\setminus R$ in lexicographic order to the first 120 five-subsets of $X$ in lexicographic order. | $17\binom{16}{2}=2040$ |
| 2 | $\{1,2,3,4,5,6\}$ | $\binom{17}{2}=136$ |

Subsets are ordered by their increasing tuples. Define

$$
Q_{R,B}=(x_i:i\in A)+(x_i^2:i\in B)+(y_j^5:j\in T_{R,B}),
\qquad I=\bigcap_{R,B}Q_{R,B}.
$$

Each of the 4556 components is primary to the coordinate prime on its support. In fact, for every $m\ge1$, $Q_{R,B}^m$ is extended from a zero-dimensional ideal primary to the homogeneous maximal ideal in the support variables. To see that this remains primary after adjoining the other variables, filter the Artinian quotient by powers of its maximal ideal. Multiplication by a polynomial nonzero modulo the radical acts injectively on each successive quotient, which is free over the polynomial ring in the other variables. Thus it acts injectively on the whole quotient.

The radical records $R$ through its missing $x$ variables and records $T$ through its $y$ variables. For each fixed $R$, the label determines $B$. All radicals are therefore distinct and have height $(17-r)+(4+r)=21$. They are pairwise incomparable. Localizing at one radical removes every other component and retains a proper ideal, so the primary decomposition is irredundant and these are exactly the associated primes. Localization and contraction of their powers now give

$$
I^{(m)}=\bigcap_{R,B} Q_{R,B}^m.
$$

This also follows from [Cooper, Embree, Hà and Hoefel, Theorem 3.7 and the paragraph following it](https://arxiv.org/pdf/1309.5082#page=6).

## Initial degree and symbolic certificate

For any monomial of total degree at most four, let $R$ consist of the indices of the $x$ variables with exponent at least two. Then $r\le2$, and the remaining positive $x$ exponents are all one, on at most $4-2r$ indices. Extend those indices to a set $B$ of size $4-2r$ disjoint from $R$. No generator of $Q_{R,B}$ divides the monomial, since each $y$ exponent is also less than five. Conversely, $x_1x_2x_3x_4x_5$ belongs to every component because $|R\cup B|=4-r\le4$. Thus $\alpha(I)=5$.

Take $M=\prod_{i=1}^{17} x_i^2$. For each component, $M$ is divisible by a product of

$$
2|A|+|B|=2(13+r)+(4-2r)=30
$$

generators counted with repetitions. Hence $M\in I^{(30)}$ and $\widehat\alpha(I)\le34/30=17/15$. This already disproves the proposed bound.

## Matching lower bound

Let $x^a y^b\in I^{(m)}$. For $r=0$ each component has label $T=B$. Divisibility by a product of $m$ generators implies

$$
m\le\sum_{i\notin B}a_i
  +\sum_{i\in B}\left\lfloor\frac{a_i}{2}\right\rfloor
  +\sum_{j\in B}\left\lfloor\frac{b_j}{5}\right\rfloor.
$$

Replace each floor by its argument and average over the four-subsets $B$ of $X$. Every index occurs in a fraction $4/17$ of these subsets. Therefore

$$
m\le\frac{15}{17}\sum_i a_i+\frac4{85}\sum_j b_j
\le\frac{15}{17}\deg(x^a y^b).
$$

All the symbolic powers above are monomial ideals, so this proves $\widehat\alpha(I)\ge17/15$ and completes the calculation.

## Finite check

Run `python check34.py` with Python 3.10 or later. The [checker](check34.py) constructs every component, verifies the support counts and both certificates, finds an excluding component for each of the 73815 monomials of total degree at most four, and checks the average coefficients using exact fractions. The localization argument and the passage to arbitrary symbolic orders are proved above.
