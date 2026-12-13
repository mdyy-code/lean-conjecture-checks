# Lean proofs and reproducible conjecture checks

[中文说明](README.zh-CN.md) · [Sun preprint (PDF)](Sun/Paper.pdf) · [Proof in one Lean file](Standalone/SunLucas.lean) · [Axiom audit](Audit.lean)

**Research drafts for independent review.** The main result is an infinite family of counterexamples to Zhi-Wei Sun’s Conjecture 5.4(ii) on Lucas sequences. The other notes concern monomial ideals and roots of tree polynomials. Each section describes exactly what the code checks.

## 1. Distinct Lucas residues

[Sun, Conjecture 5.4(ii), p. 19](https://arxiv.org/pdf/1202.6589#page=19) asks for infinitely many qualifying odd primes for each admissible integer $A$. For $t\ge 2$ take

$$
A=2-27(t^3-t)^2.
$$

The only possible prime is $5$, and it qualifies exactly when $t\equiv \pm 2\pmod 5$. For instance, $A=-970$ gives just $5$, whereas $A=-97198$ gives the empty set. Infinitely many admissible parameters give the empty set.

- [English proof](Sun/Paper.md) · [TeX](Sun/Paper.tex) · [Chinese proof](Sun/Paper.zh-CN.md)
- [Statement and classification](Sun/Main.lean) · [order criteria for both sequences](Sun/Order.lean) · [local cubic obstruction](Sun/Local.lean)
- The statement `Sun.refutation` is `¬ Sun.Conjecture54ii`. To inspect the hypotheses and endpoint, start with `Sun.Good` in the [definitions](Sun/Main.lean). The proof covers all primes. The accompanying Python searches are diagnostics.
- The order criterion for part (i) leaves the infinitude question open here.

## 2. Two different Waldschmidt constants

| Question | Result | Scope of verification |
|---|---|---|
| [Camarneiro et al., Conjecture 4.24](https://arxiv.org/pdf/2101.04008#page=20) | Sharp lower bound for the **naive** constant, including examples attaining equality | Lean proves the finite exponent model, the real infimum bound and equality. The [dictionary](Waldschmidt/Bridge.md) proves the translation from monomial ideals on paper. |
| [Basak, Bijender and Kumar, Question 4.14](https://borowiecki.dev/pdf/2611.19424#page=16) | The proposed lower bound for the **usual symbolic** constant fails for an ideal in 34 variables with $e=21$ and $\alpha(I)=5$. The exact constant is $17/15<25/22$. | [Mathematical proof](Waldschmidt/Counterexample.md) and [finite Python check](Waldschmidt/check34.py). The localization and all-orders arguments are on paper. |

For the first result write $a=\alpha(I)$ and $a-1=ek+r$ with $0\le r<e$. The optimal naive lower bound at fixed $a,e$ is

$$
\widetilde\alpha(I)\ \ge\ \frac{e(k+1)(k+2)}{e(k+2)-r}\ \ge\ \left\lceil a/e\right\rceil.
$$

[English proof](Waldschmidt/Paper.md) · [Chinese proof](Waldschmidt/Paper.zh-CN.md) · [Lean lower bound](Waldschmidt/Constant.lean) · [Lean sharpness](Waldschmidt/Equality.lean)

## 3. Repeated Wiener roots

A 25-vertex tree has Wiener polynomial $6z(z+1)(3z+2)^2$. This answers the existence part of [Wang, Problem 8](https://arxiv.org/pdf/1807.10967#page=10). [Lean](Wiener/Tree25.lean) checks the explicit distance model and the multiplicity of $-2/3$. The [Chinese proof](Wiener/Example.zh-CN.md) also treats diameter four.

The [computer-assisted census](Wiener/Census.md) gives least order 25 and 465 nonisomorphic witnesses with 119 distinct polynomials. Two arithmetic tests use the **same tree generator**. Both the exclusion of smaller orders and completeness at order 25 depend on the exhaustive computation. See the [report](Wiener/Report.txt) and [cross-check](Wiener/CrossCheck.md).

## Reproduce

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later. The project pins Lean 4.36.0 and [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The first run needs internet access and space for the toolchain and dependencies. Run from the project root.

~~~sh
git clone --branch v1.0.0 --depth 1 https://github.com/mdyy-code/lean-conjecture-checks.git
cd lean-conjecture-checks
python verify.py --fetch
~~~

| Command | Checks |
|---|---|
| `python verify.py` | Build the three Lean libraries, audit 31 declarations, recompile the separate Sun file with its 17 declarations and run the Python checks. Use after fetching the cache. |
| `python verify.py --checks-only` | Python standard library only. Checks the archived witnesses and totals without regenerating trees. |
| `python verify.py --checks-only --census` | Also regenerate both exhaustive searches and compare to the archived results. Requires PowerShell 7 with `Add-Type`. |
| `node Waldschmidt/verify-naive.mjs` | Optional finite tests of the selection argument and equality family. |
| `lake env lean Audit.lean` | Print all 31 axiom reports after `lake build`. |

The [verifier](verify.py) permits only `propext`, `Classical.choice` and `Quot.sound` in the reported dependencies. The standalone file imports Mathlib and needs no other local Lean modules. Its 17 checks duplicate the Sun portion of the 31.

## Status and provenance

OpenAI ChatGPT/Codex contributed substantially to problem selection, mathematical arguments, formal proofs, software, searches and writing. These notes have not been independently peer reviewed. The literature search cannot establish priority. A successful Lean run concerns the statements encoded in the files. Readers are invited to compare them with the linked original statements and report discrepancies with a file name and theorem or example.
