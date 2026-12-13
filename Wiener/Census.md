# The first repeated Wiener roots away from $-1$

[Wang, Problem 8](https://arxiv.org/pdf/1807.10967#page=10) asks, in particular, whether a tree can have a repeated Wiener root other than $-1$. This note answers that existence question and looks for all witnesses of least order. The classification of arbitrary connected graphs or trees remains outside its scope.

**Computer-assisted theorem.** Among trees with at least two vertices, the least order for a repeated Wiener root other than $-1$ is 25. Exactly 465 pairwise nonisomorphic trees attain this minimum. Their Wiener polynomials take 119 distinct values. All their repeated roots have multiplicity two.

| Repeated root or conjugate pair | Number of trees | Common divisor of $W_T(z)/z$ and its derivative, up to scaling |
|:---|---:|:---|
| $-2/3$ | 17 | $3z+2$ |
| $-1\pm i$ | 432 | $z^2+2z+2$ |
| $(-1\pm i\sqrt{15})/4$ | 16 | $2z^2+z+2$ |

Only one of the 465 trees has diameter 4. It consists of a central vertex with ten neighbors carrying $9,2,1,1,1,0,0,0,0,0$ additional pendant leaves. Its polynomial is

$$
24z+96z^2+126z^3+54z^4=6z(z+1)(3z+2)^2 .
$$

The restriction to nontrivial trees keeps the zero polynomial out of consideration. Throughout, $W_T$ counts unordered pairs of distinct vertices by their distance, with no constant term.

## Proof and enumeration procedure

### 1. Enumerating the trees

A centroid of a tree of order $n$ is a vertex such that every component after its deletion has at most $\lfloor n/2\rfloor$ vertices. If a vertex has a larger component, moving into it decreases the maximum component size. Indeed the component on the side just left has fewer than $n/2$ vertices and all others are proper subsets of the previously largest one. A finite tree therefore has a centroid.

There are at most two centroids. Starting from a centroid, a branch of size less than $n/2$ contains no centroid, since every vertex inside has a complementary component of size greater than $n/2$. A branch of size exactly $n/2$ contains one other centroid, adjacent to the first, by the same argument applied to its proper subbranches. The two halves on either side of this edge are rooted at the incident vertices.

A rooted tree is determined up to rooted isomorphism by the multiset of rooted trees hanging from its root. Search.cs first catalogs all rooted trees of each size from 1 to 12. For size $m$ it enumerates every multiset of catalog entries of total size $m-1$, ordered by size and then list index. This recurrence produces each rooted isomorphism type exactly once, by induction. To enumerate trees of order $n\le25$ rooted at a centroid, the same recursion is used with child sizes at most $\lfloor n/2\rfloor$. Every unrooted type occurs at least once. When $n$ is even an unrooted type occurs twice exactly when its two halves of order $n/2$ are nonisomorphic as rooted trees. If $r_m$ denotes the number of rooted types of size $m$, the excess over the unrooted count is then $\binom{r_{n/2}}{2}$. For odd $n$ there is no excess.

The sieve tests every centroid-rooted type, including duplicates. This cannot discard any unrooted type. For the separate count of trees with a repeated root at $-1$, the two halves of a bicentroidal tree are compared using a canonical parenthesis word. Each word encloses the sorted words of the children. The first half comprises the root and all children except the last, and the second half is the unique largest child, of size $n/2$. One of the two possible orders is retained, with ties allowed.

### 2. Counting the distances

For a rooted tree $A$ define $L_A(z)=\sum_{u\in A}z^{d(u,\mathrm{root})}$. Joining the roots of disjoint rooted trees $A,B$ by an edge and retaining the first root gives

$$
L_{A\leftarrow B}=L_A+zL_B,\qquad
W_{A\leftarrow B}=W_A+W_B+zL_A L_B .
$$

Every pair crossing the edge contributes the sum of the two depths plus one, proving the formulas. The program starts at a singleton with $L=1$ and $W=0$ and uses these coefficient recurrences whenever it appends a branch. No floating-point distances or root approximations are used.

### 3. Excluding repeated roots

For $n\ge2$ the coefficient of $z$ is $n-1$, so zero is simple. Put $P=W_T/z$ and remove every factor $1+z$ by exact division. Write $F=P/(1+z)^a$, where $a$ is maximal. A repeated root away from $-1$ exists precisely when $F$ and $F'$ have a nonconstant common factor over $\mathbb Q$.

If $\deg F<2$, discard the tree. Otherwise test the gcd over the prime fields of orders $509,521,523,541$, stopping at the first constant gcd. These tests give rigorous exclusions. The degree of $P$ is at most 23 and its leading coefficient is between 1 and $\binom{25}{2}=300$. The leading coefficient of $F$ is the same since all removed factors are monic. Thus both $F,F'$ retain their degrees modulo each prime. If they have a common factor over $\mathbb Q$, their integer resultant vanishes, so their resultant in every test field vanishes as well. A constant gcd in any one field proves the absence of a repeated root. Passing all four tests only makes a tree a candidate.

All integers in the sieve fit the data types used. In the successive divisions by $1+z$, each intermediate evaluation at $-1$ after $a$ such divisions is a coefficient of $P/(1+z)^{a+1}$ up to sign, at index at most $23-a$. The binomial series and the coefficient sum of $P$ bound its absolute value by $300\binom{23}{a}\le405623400$. The same bound applies to partial evaluations and the division coefficients. In modular division input coefficients are reduced to $[0,p-1]$ and each stored intermediate is less than $25p^2$. Counts of tree types use 64-bit integers.

### 4. Results and exact checks

There are 63,242,255 unrooted types of orders 2 through 24. All are excluded by the sieve. In particular, the single candidate of order 23 that passes the first three primes fails at 541. At order 25 the sieve retains 465 of the 104,636,890 unrooted types.

| Order | Unrooted types | Centroid-rooted types tested | Through 509 | Through 521 | Through 523 | Through 541 |
|---:|---:|---:|---:|---:|---:|---:|
| 19 | 317,955 | 317,955 | 638 | 1 | 0 | 0 |
| 20 | 823,065 | 1,081,186 | 2,172 | 0 | 0 | 0 |
| 21 | 2,144,505 | 2,144,505 | 4,223 | 11 | 0 | 0 |
| 22 | 5,623,756 | 7,319,317 | 14,168 | 26 | 0 | 0 |
| 23 | 14,828,074 | 14,828,074 | 28,715 | 51 | 1 | 0 |
| 24 | 39,299,897 | 50,654,892 | 98,965 | 203 | 0 | 0 |
| 25 | 104,636,890 | 104,636,890 | 203,615 | 786 | 465 | 465 |

For every survivor, the independent Python checker decodes its parenthesis word as a tree. It sorts subtrees recursively and minimizes the resulting code over all choices of root to check pairwise nonisomorphism. It recomputes every distance by breadth-first search. Finally, for each of the 119 distinct polynomials it computes $\gcd(P,P')$ directly over $\mathbb Q$ using exact fractions. This gives the three squarefree gcds in the table, with the indicated frequencies. A root of multiplicity $m$ in $P$ occurs with multiplicity $m-1$ in this gcd. This proves the stated multiplicities.

As a separate check, the Python program computes the census totals from the generating functions

$$
R(x)=\sum_{j\ge1} r_jx^j=x\prod_{j\ge1}(1-x^j)^{-r_j},
\qquad
T(x)=R(x)-\tfrac12\big(R(x)^2-R(x^2)\big).
$$

The first identity follows from the root multiset. The second follows by distinguishing a vertex, an edge, or an oriented edge in a tree. Indeed, relative to the center of the tree (a vertex or an edge), each distinguished noncentral vertex or edge corresponds to an oriented edge. A marked vertex gives the outgoing edge toward the center and a marked edge gives the orientation away from the center. When the center itself is an edge, either endpoint marked gives the corresponding orientation of that edge. A marked center gives the unmarked tree. Thus vertex-rooted plus edge-rooted trees count unrooted plus oriented-edge-rooted trees. The last two edge-based generating functions count unordered and ordered pairs of rooted trees respectively.

The totals agree at every order, also matching [OEIS A000055](https://oeis.org/A000055) and [A000081](https://oeis.org/A000081). The algorithm recovers the two and 54 trees with a repeated root at $-1$ in orders 9 and 16 reported by [Wang, §6](https://arxiv.org/pdf/1807.10967#page=10). At order 25 it counts 171,460 such trees. These checks strengthen confidence in the enumeration. The exclusion step for nonsurvivors still relies on executing the C# program. The census has not been formalized in Lean. $\square$

## Reproduction

The directory contains the C# enumerator Search.cs, PowerShell driver Run.ps1, full output Report.txt, Python verifier check.py and saved verification output Check.txt. They require PowerShell 7 with Add-Type and Python 3 with its standard library. From this directory, execute in a fresh PowerShell session

~~~powershell
./Run.ps1 | Set-Content -Encoding utf8 Fresh.txt
if ((Get-Content Fresh.txt -Raw).Replace("`r","").TrimEnd() -cne (Get-Content Report.txt -Raw).Replace("`r","").TrimEnd()) { throw "Report mismatch" }
python check.py
~~~

To check the saved output without rerunning the sieve, run only `python check.py`. The repository command `python verify.py --checks-only --census` also runs the [second arithmetic check](CrossCheck.md). This verifies all surviving witnesses and census totals. Reproduce the sieve as well for the minimality claim. The C# source may alternatively be compiled as a standalone console program. Its default argument range is orders 2 through 25.
