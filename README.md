# Lean 4 verification of deflation varimax and federated ICA

Selected Lean 4 proofs and a counterexample for the preprints *Optimal vintage factor analysis with deflation varimax* and *Federated Independent Component Analysis via Spectral Alignment and Robust Aggregation*. [arXiv:2310.10545v4](https://arxiv.org/abs/2310.10545v4) · [arXiv:2505.20532v4](https://arxiv.org/abs/2505.20532v4)

This independent formalization project was inspired by Google DeepMind’s [Formal Papers & PaperLib](https://github.com/google-deepmind/formal-papers).

## 核验范围

本次使用 Lean 4.19.0 和 Mathlib v4.19.0 核验两篇 arXiv v4 的确定性结果。项目将警告当作错误，并用 `#print axioms` 检查核心声明。核验通过的声明依赖 `propext`、`Classical.choice` 和 `Quot.sound`，无需自定义公理或 `sorry`。

## Optimal vintage factor analysis with deflation varimax

| 原文位置 | Lean 中核验的内容 |
|---|---|
| 式 (2.3)–(2.4)、(B.13) | 有限样本四次目标的方向导数，导数带负号。对单位向量，投影梯度与该向量正交。 |
| Lemma 1 和 Appendix B.3 | 同一正交变换作用到输入和初始化后，任意步数的投影梯度迭代满足等变关系。也核验了归一化分母的平方恒等式。 |
| 式 (B.14)–(B.15) | 对已经写成多项式的总体目标求切向导数，得到 (B.15) 最右侧的分量。此处把 (B.14) 的矩公式作为输入。 |
| 无噪声的四次对比度 | 在单位球面上，四次幂和等于 1 当且仅当只存在一个非零坐标且其值为 ±1。 |
| Theorem 4 的确定性步骤 | 已有逐列误差界可相加为平方 Frobenius 误差界。若正交化选取最近的正交矩阵，对齐目标的距离至多放大两倍。 |

**发现一处重复出现的符号问题。** (B.15) 中间项的系数应为 `−1/3`，与样本梯度 (B.13)、总体目标 (B.14) 以及 (B.15) 的最右侧一致。Appendix B.3 的梯度变换推导也把两处 `−1/(3n)` 排成了正号。把该推导的两个系数都改回负号，Lemma 1 的等变性仍成立。样本有限时的 PGD 收敛、矩阵浓缩和 minimax 上下界尚未形式化。[arXiv v4 PDF，pp. 38–39](https://arxiv.org/pdf/2310.10545v4#page=38) · [Lean 源码](DeflationVarimax.lean)

## Federated Independent Component Analysis via Spectral Alignment and Robust Aggregation

| 原文位置 | Lean 中核验的内容 |
|---|---|
| 式 (11) | 理想情形下，取绝对值后，两个原子的 Gram 项恰好是同簇指示值。任意输入的绝对 Gram 也对逐列翻号不变。 |
| Lemma 3 | 给定分位数的样本覆盖性质，对任意几何中位数证明多数可靠界，包括对 `p` 取下确界的形式。 |
| Appendix A.1 | 等距映射保持 k-means 平方损失。将中心投影回数据子空间只会降低损失。用同一个分组编号，可在两个问题之间双向搬运最优解。 |
| Theorem 1，式 (38) | 给定 Lemma 5 提供的对齐后可靠比例 `p/(1+δ)`，推出误差系数 `2p/(2p−1−δ)`。 |

**Lemma 6 需要说明如何选取并列最优解。** 令目标矩阵为 `I₂`，三个客户端各给出一个单位原子 `(0,1)`、`(3/5,4/5)`、`(24/25,7/25)`。按 oracle 匹配分别落在第 2、2、1 个分量，所以满足分量覆盖条件 (9)。绝对 Gram 具有显式的二列因子分解，且两种 k-means 解 `{{0,1},{2}}`、`{{0},{1,2}}` 的未归一化平方损失都为全局最小值 `219/1250`。更换标签无法使这两个分组一致。式 (11) 的正标量归一化与秩二谱坐标下的等距变换都保留这个并列。

Appendix A.1 可以先取算法在 `Q` 上选出的最优解，再在 `M^(r)` 上选取由等距映射对应的最优解。这样两边使用同一个分组。该例的误差超出式 (54) 的小误差条件。含扰动的谱聚类界、符号对齐界和 Theorem 3 的概率界尚未形式化。[arXiv v4 Appendix A.1](https://arxiv.org/html/2505.20532v4#A1.SS1) · [Lean 源码](FedICA.lean) · [反例源码](FedICATies.lean)

## 复现

安装 `elan` 后，在本目录运行以下命令。`lean-toolchain` 固定 Lean 版本，`lake-manifest.json` 锁定 Mathlib 及其依赖的提交。

```sh
lake exe cache get
lake build
```
