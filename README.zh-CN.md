# 猜想研究与 Lean 复核工程

[English](README.md) · [Sun 英文论文 PDF](Sun/Paper.pdf) · [Sun 单文件 Lean 证明](Standalone/SunLucas.lean) · [公理核查清单](Audit.lean)

这是供独立复核的研究初稿。建议先看 Sun 反例的[中文证明](Sun/Paper.zh-CN.md)，再逐条对照 [Lean 定义和定理](Sun/Main.lean)。

## 一、Sun 关于 Lucas 数列的猜想 5.4(ii)

[原文第 19 页](https://arxiv.org/pdf/1202.6589#page=19)要求对满足 $|A|>2$ 且 $2-A$ 不是整数平方的每个 $A$，都存在无穷多个合格的奇素数。在 $p\nmid A^2-4$ 时，合格条件是 $U_n(A,1)$ 从第 1 项到第 $(p-(\frac{A^2-4}{p}))/2$ 项模 $p$ 两两不同。

**反例族。** 对整数 $t\ge 2$ 取 $A=2-27(t^3-t)^2$。当 $t\equiv\pm2\pmod5$ 时，合格素数恰有一个，等于 $5$。其余情形下没有合格素数。例如 $A=-970$ 时只有 $5$，$A=-97198$ 时一个也没有。

| Lean 定理 | 含义 |
|---|---|
| [Sun.eligible_iff](Sun/Main.lean) | 对整个参数族给出合格素数的充要条件 |
| [Sun.refutation](Sun/Main.lean) | 结论为 `¬ Sun.Conjecture54ii` |
| [Sun.infinitely_many_empty](Sun/Main.lean) | 无穷多个满足原题假设的参数连一个合格素数都没有 |
| [Sun.joint_classification](Sun/Order.lean) | 对 $p\ge 7$ 且 $p\nmid A^2-4$，用特征根的乘法阶判定两个序列的互异性 |
| [Sun.local_obstruction](Sun/Local.lean) | 证明[英文稿](Sun/Paper.md)引理 3 中的局部三次障碍 |

第 (i) 问的无穷性没有在这里解决。数值搜索用于交叉检查，反例族的证明涵盖所有素数。

## 二、单项式理想的两个问题

**朴素 Waldschmidt 常数。** 对 [Camarneiro 等人的猜想 4.24](https://arxiv.org/pdf/2101.04008#page=20)，设 $a$ 为初始次数，$e$ 为关联素理想高度的最大值，写 $a-1=ek+r$，其中 $0\le r<e$。所得最优下界为

$$
\widetilde\alpha(I)\ge\frac{e(k+1)(k+2)}{e(k+2)-r}\ge\left\lceil a/e\right\rceil.
$$

[中文证明](Waldschmidt/Paper.zh-CN.md)与[英文证明](Waldschmidt/Paper.md)给出完整论证。Lean 证明了指数模型中的[下界](Waldschmidt/Constant.lean)及[达到下界的构造](Waldschmidt/Equality.lean)。[对应说明](Waldschmidt/Bridge.md)用纸面论证把原问题转为这一模型，未形式化全部交换代数背景。

**通常符号幂的 Waldschmidt 常数。** [Basak、Bijender 和 Kumar 的问题 4.14](https://borowiecki.dev/pdf/2611.19424#page=16)有一个 [34 变量反例](Waldschmidt/Counterexample.md)。它满足 $e=21$、$\alpha(I)=5$，精确常数为 $17/15$，比所猜下界 $25/22$ 小 $1/330$。[Python 脚本](Waldschmidt/check34.py)核对 4,556 个分量和 73,815 个低度单项式。局部化和任意阶的论证见文稿。本项尚未在 Lean 中形式化。

## 三、树的 Wiener 多项式重根

[Wang 的问题 8](https://arxiv.org/pdf/1807.10967#page=10)问是否有树具有不同于 $-1$ 的重根。[25 顶点实例](Wiener/Example.zh-CN.md)的多项式为 $6z(z+1)(3z+2)^2$。[Lean](Wiener/Tree25.lean)核验显式距离公式下的计数及 $-2/3$ 的重数。

[完整枚举](Wiener/Census.md)得到最小阶为 25，这一阶共有 465 棵互不同构的树满足条件，对应 119 种多项式。最小性和计数依赖计算机枚举。[第二种筛法](Wiener/CrossCheck.md)使用了同一个树生成器，改用不同的多项式算法和四个素数。此处没有给出所有阶的分类。

## 复现

安装 Git、[elan](https://github.com/leanprover/elan) 和 Python 3.10 或更高版本。在项目根目录运行。首次下载依赖需要联网。工程固定使用 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

~~~sh
git clone --branch v1.0.0 --depth 1 https://github.com/mdyy-code/lean-conjecture-checks.git
cd lean-conjecture-checks
python verify.py --fetch
~~~

- 后续运行 `python verify.py` 即可编译全部模块、核查 31 项公理依赖、单独编译 Sun 合并文件，并运行四个 Python 脚本。合并文件重复核查其中的 17 项。
- `python verify.py --checks-only` 只需要 Python 标准库，复核已存的枚举结果。
- `python verify.py --checks-only --census` 另外从头运行两套枚举，需要支持 `Add-Type` 的 PowerShell 7。
- `node Waldschmidt/verify-naive.mjs` 可额外运行朴素常数的有限实例检查。
- 编译后运行 `lake env lean Audit.lean` 可看公理明细。程序只允许 `propext`、`Classical.choice` 和 `Quot.sound`。

OpenAI ChatGPT/Codex 深度参与选题、推导、检索、形式化、程序设计及撰稿。以上成果未经过独立同行评审，不能据公开检索断言首创。欢迎核对原命题与代码定义，反馈时请附文件名和定理名或具体反例。
