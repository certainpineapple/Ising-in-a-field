# Ising models · 伊辛模型研究稿

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

**34 manuscripts in English and Chinese** · [Reading guide](output/pdf/overview/Ising-results-en.pdf) · [Collected papers](output/pdf/Ising-en.pdf) · [Sources and scope](CITATIONS.md) · [Reproduce the checks](VERIFICATION.md)

**34 篇中英文研究稿** · [五页导读](output/pdf/overview/Ising-results-zh.pdf) · [中文合订本](output/pdf/Ising-zh.pdf) · [文献与结论范围](CITATIONS.md) · [复算与编译](VERIFICATION.md)

## Selected results

**[Critical temperature from a high-field expansion](output/pdf/interval-en.pdf)** · For the nearest-neighbor Ising ferromagnet on a hypercubic lattice in **d ≥ 3**, one coefficient of the magnetization series gives **two-sided bounds on the zero-field critical coupling**. Expand the magnetization M divided by tanh h in powers of sech² h, where h is the dimensionless magnetic field. The input is the entire order-N coefficient as a polynomial in exp(−4K), where K is the coupling. The interval width is O(N<sup>−1/5</sup>) in three dimensions, O(N<sup>−1/3</sup>(1+log N)<sup>2/3</sup>) in four and O(N<sup>−1/3</sup>) in each fixed higher dimension. Large constants limit the precision at low orders.

**[Ising pressure in a magnetic field](output/pdf/integrals-en.pdf)** · In every fixed dimension d ≥ 1, a single definite integral with an elementary integrand gives the pressure of the nearest-neighbor Ising model on a hypercubic lattice for all real directional couplings and all real uniform fields. Evaluating the integral still involves large configuration counts.

**[Recovering critical spin correlations](output/pdf/recovery-en.pdf)** · At the square-lattice critical point, the order needed to recover a fixed fraction of the zero-field two-point function at distance R grows as **R<sup>15/4</sup>**. This holds for any fraction strictly between zero and one when summing the series in sech² h directly. The three-dimensional limit law assumes additional scaling-limit results.

**[Equal pressures, different Gibbs states](output/pdf/pressure-states-en.pdf)** · Two connected subgraphs of the square lattice have identical pressure at all positive temperatures and real fields, and identical minimum energy costs for flipping any given number of spins. At zero field one exhibits phase coexistence at low temperature. The other has a unique Gibbs state at every positive temperature.

## 主要结果

**[从强场展开估计临界温度](output/pdf/interval-zh.pdf)**　在**三维及以上**超立方格的最近邻铁磁 Ising 模型中，记无量纲外场为 h、耦合为 K。将磁化强度 M 除以 tanh h，再按 sech² h 展开。只用第 N 阶系数关于 exp(−4K) 的完整多项式，就能给出**零场临界耦合的上下界**。区间宽度在三维为 O(N<sup>−1/5</sup>)，四维为 O(N<sup>−1/3</sup>(1+log N)<sup>2/3</sup>)，固定维数 d ≥ 5 时为 O(N<sup>−1/3</sup>)。显式常数较大，低阶时区间可能很宽。

**[外场下的 Ising 压强](output/pdf/integrals-zh.pdf)**　在每个固定维数 d ≥ 1，超立方格上最近邻 Ising 模型的压强都可以写成一重定积分。被积函数是初等函数，公式适用于各方向的任意实耦合和任意实均匀外场。实际求值仍需大规模构型计数。

**[强场展开恢复临界关联所需的阶数](output/pdf/recovery-zh.pdf)**　在临界正方格上，逐项累加 sech² h 展开，若要恢复距离 R 处零场两点函数的任意固定比例（介于 0 和 1 之间），所需阶数按 **R<sup>15/4</sup>** 增长。三维的极限分布另以相应的标度极限结论为前提。

**[压强相同，Gibbs 态不同](output/pdf/pressure-states-zh.pdf)**　我们构造了两张连通的正方格子图。两者在所有正温度和实外场下压强相同，翻转任意指定数目自旋的最低能量代价也相同。零场下，一张图在低温时出现相共存，另一张图在所有正温度下都只有一个 Gibbs 态。

These are working papers with proposed proofs for review. AI systems contributed substantially to the mathematics, literature review and writing. See [Human and AI contributions](AI_CONTRIBUTIONS.md). The [earlier edition](https://github.com/certainpineapple/Ising-in-a-field/tree/archive-40) and a [crosswalk](ARCHIVE.md) remain available.

本辑为供复核的研究稿。AI 实质参与了推导、文献核查与撰写，详见[贡献说明](AI_CONTRIBUTIONS.md)。[旧版 40 篇](https://github.com/certainpineapple/Ising-in-a-field/tree/archive-40)完整保留，部分题目和范围的变化见[旧稿对照表](ARCHIVE.md)。

## A · High-field series and the critical point · 强场级数与临界点

On a hypercubic lattice in d ≥ 2, let the independent coupling parameters and the nonzero uniform field vary jointly. On every nonempty open subset of this parameter space where all directional couplings are positive, the [pressure and all its mixed derivatives](output/pdf/algebra-en.pdf) are algebraically independent over the function field specified in A02. This includes the linear coupling families defined there.

在 d ≥ 2 的超立方格上，让独立耦合参数和非零均匀外场共同变化。在各方向耦合均为正的联合参数域的任意非空开集上，[压强及其关于这些参数和外场的全部混合偏导](output/pdf/algebra-zh.pdf)在 A02 指定的函数域上代数独立。该结论也适用于文中定义的线性耦合族。

| ID | English PDF | 中文 PDF | Source · 源码 |
| --- | --- | --- | --- |
| [A01](CITATIONS.md#a01) | [Bracketing the transition from one coefficient](output/pdf/interval-en.pdf) | [由单个系数多项式估计临界点](output/pdf/interval-zh.pdf) | [TeX](papers/interval/main.tex) · [Checks](checks/interval/) |
| [A02](CITATIONS.md#a02) | [Mixed derivatives and spectral representations](output/pdf/algebra-en.pdf) | [混合偏导与谱表示](output/pdf/algebra-zh.pdf) | [TeX](papers/algebra/main.tex) · [Checks](checks/algebra/) |
| [A03](CITATIONS.md#a03) | [Winding rank and cyclic covers](output/pdf/covers-en.pdf) | [绕行秩与多素数覆盖](output/pdf/covers-zh.pdf) | [TeX](papers/covers/main.tex) · [Checks](checks/covers/) |
| [A04](CITATIONS.md#a04) | [Rooted coefficients on rings of split graphs](output/pdf/rings-en.pdf) | [拆点环接后的逐点系数](output/pdf/rings-zh.pdf) | [TeX](papers/rings/main.tex) · [Checks](checks/rings/) |
| [A05](CITATIONS.md#a05) | [Finite information in positive chain mixtures](output/pdf/chain-width-en.pdf) | [正链混合中的有限信息](output/pdf/chain-width-zh.pdf) | [TeX](papers/chain-width/main.tex) |
| [A06](CITATIONS.md#a06) | [Can the coefficients obey an algebraic recurrence?](output/pdf/recurrence-en.pdf) | [割边数与代数递推](output/pdf/recurrence-zh.pdf) | [TeX](papers/recurrence/main.tex) · [Checks](checks/recurrence/) |
| [A25](CITATIONS.md#a25) | [Elementary integrals for the Ising pressure](output/pdf/integrals-en.pdf) | [Ising 压强的初等积分表示](output/pdf/integrals-zh.pdf) | [TeX](papers/integrals/main.tex) · [Checks](checks/integrals/) |
| [A30](CITATIONS.md#a30) | [How many terms recover a critical correlation?](output/pdf/recovery-en.pdf) | [恢复临界关联需要多少阶？](output/pdf/recovery-zh.pdf) | [TeX](papers/recovery/main.tex) · [Checks](checks/recovery/) |

## B · Geometry and phase transitions · 图的几何与相变

[Planar carpets](output/pdf/critical-en.pdf) with the same volume growth exponent one can have different rates of decay of critical spin correlations. On [regular hyperbolic tilings](output/pdf/balls-en.pdf), consider local limits rooted at bounded distance from the boundary of growing balls. Both free and wired FK-Ising percolation thresholds in these limits equal the uniqueness threshold of the full tiling.

体积增长指数同为一的[平面地毯图](output/pdf/critical-zh.pdf)可以有不同的临界关联衰减规律。在[正则双曲镶嵌](output/pdf/balls-zh.pdf)中，从离球边界有界距离处取局部极限，自由与接线边界下的 FK-Ising 渗流阈值都等于完整镶嵌的唯一性阈值。

| ID | English PDF | 中文 PDF | Source · 源码 |
| --- | --- | --- | --- |
| [B07](CITATIONS.md#b07) | [Isoperimetry and the onset of percolation](output/pdf/profiles-en.pdf) | [等周下界能否保证渗流？](output/pdf/profiles-zh.pdf) | [TeX](papers/profiles/main.tex) |
| [B08](CITATIONS.md#b08) | [Critical correlations on carpets of growth exponent one](output/pdf/critical-en.pdf) | [增长指数一的临界地毯](output/pdf/critical-zh.pdf) | [TeX](papers/critical/main.tex) · [Checks](checks/critical/) |
| [B09](CITATIONS.md#b09) | [The magnetization jump on variable frames](output/pdf/jump-en.pdf) | [变倍率外框上的磁化跳跃](output/pdf/jump-zh.pdf) | [TeX](papers/jump/main.tex) · [Checks](checks/jump/) |
| [B10](CITATIONS.md#b10) | [Weighted cuts and uniform order](output/pdf/cohesion-en.pdf) | [加权割与一致有序](output/pdf/cohesion-zh.pdf) | [TeX](papers/cohesion/main.tex) |
| [B11](CITATIONS.md#b11) | [Ordering near the boundary of hyperbolic balls](output/pdf/balls-en.pdf) | [双曲球边缘的相变](output/pdf/balls-zh.pdf) | [TeX](papers/balls/main.tex) |
| [B26](CITATIONS.md#b26) | [Long-range order on square frames](output/pdf/radial-order-en.pdf) | [变倍率外框上的长程有序判据](output/pdf/radial-order-zh.pdf) | [TeX](papers/radial-order/main.tex) · [Checks](checks/radial-order/) |
| [B27](CITATIONS.md#b27) | [Rim width and critical temperature](output/pdf/rim-width-en.pdf) | [外框宽度与临界温度](output/pdf/rim-width-zh.pdf) | [TeX](papers/rim-width/main.tex) · [Checks](checks/rim-width/) |
| [B28](CITATIONS.md#b28) | [Equal pressures and flip energies, different Gibbs states](output/pdf/pressure-states-en.pdf) | [相同压强与最低翻转能，不同相结构](output/pdf/pressure-states-zh.pdf) | [TeX](papers/pressure-states/main.tex) · [Checks](checks/pressure-states/) |
| [B29](CITATIONS.md#b29) | [Graph balls and geodesic disks in hyperbolic tilings](output/pdf/ball-moments-en.pdf) | [双曲镶嵌的图球与测地盘](output/pdf/ball-moments-zh.pdf) | [TeX](papers/ball-moments/main.tex) · [Checks](checks/ball-moments/) |
| [B34](CITATIONS.md#b34) | [Common low-energy contours and different local responses](output/pdf/contour-response-en.pdf) | [相同的低能畴壁与不同的局部响应](output/pdf/contour-response-zh.pdf) | [TeX](papers/contour-response/main.tex) · [Checks](checks/contour-response/) |

## C · Correlations and transfer spectra · 关联衰减与转移谱

For the nearest-neighbor ferromagnet on a hypercubic lattice in a positive field, the [shortest connecting network](output/pdf/trees-en.pdf) gives an exponential upper bound on spin cumulants of every fixed order. Its length is measured in the two-point inverse correlation norm. For three distinct macroscopic points the decay rate is exact.

对正外场下超立方格上的最近邻铁磁模型，用两点逆关联长度定义的范数度量[最短连通网络](output/pdf/trees-zh.pdf)，其长度给出各固定阶自旋累积量绝对值的指数衰减上界。当三个点的宏观极限位置互异时，三点函数的连通部分恰好达到这一衰减率。

| ID | English PDF | 中文 PDF | Source · 源码 |
| --- | --- | --- | --- |
| [C12](CITATIONS.md#c12) | [The total response beyond a graph distance](output/pdf/agler-en.pdf) | [有外场时远点的总响应](output/pdf/agler-zh.pdf) | [TeX](papers/agler/main.tex) · [Checks](checks/agler/) |
| [C13](CITATIONS.md#c13) | [The shortest network for spin cumulants](output/pdf/trees-en.pdf) | [最短网络和三点关联](output/pdf/trees-zh.pdf) | [TeX](papers/trees/main.tex) · [Checks](checks/trees/) |
| [C14](CITATIONS.md#c14) | [Field derivatives of the directional mass](output/pdf/slopes-en.pdf) | [质量的场导数随方向如何改变？](output/pdf/slopes-zh.pdf) | [TeX](papers/slopes/main.tex) · [Checks](checks/slopes/) |
| [C15](CITATIONS.md#c15) | [Transfer spectra at integer mass thresholds](output/pdf/layer-edge-en.pdf) | [整数质量阈值的转移谱](output/pdf/layer-edge-zh.pdf) | [TeX](papers/layer-edge/main.tex) · [Checks](checks/layer-edge/) |
| [C16](CITATIONS.md#c16) | [Competing windings on sheared tori](output/pdf/shear-en.pdf) | [剪切环面上的双向交叉](output/pdf/shear-zh.pdf) | [TeX](papers/shear/main.tex) · [Checks](checks/shear/) |

## D · Zeros and critical fluctuations · 零点与临界涨落

The [Lee–Yang edge bounds the distance to the nearest Fisher zero](output/pdf/edge-en.pdf). On a square torus of side L in a real field h, the distance in complex coupling from the zero-field critical point is O(h<sup>8/15</sup>) as h decreases to zero and Lh<sup>8/15</sup> tends to infinity. Whether the bound is sharp remains open.

[从 Lee–Yang 边缘估计 Fisher 零点](output/pdf/edge-zh.pdf)　在边长 L 的正方格环面上，实外场 h 从正侧趋零且 Lh<sup>8/15</sup> 趋于无穷时，复耦合平面上零场临界点到最近 Fisher 零点的距离为 O(h<sup>8/15</sup>)。这一上界能否取到仍待确定。

| ID | English PDF | 中文 PDF | Source · 源码 |
| --- | --- | --- | --- |
| [D17](CITATIONS.md#d17) | [From the field edge to Fisher zeros](output/pdf/edge-en.pdf) | [从磁场边缘到复温度零点](output/pdf/edge-zh.pdf) | [TeX](papers/edge/main.tex) |
| [D18](CITATIONS.md#d18) | [Zeros at the Wulff transition](output/pdf/droplet-en.pdf) | [Wulff 过渡处的零点](output/pdf/droplet-zh.pdf) | [TeX](papers/droplet/main.tex) · [Checks](checks/droplet/) |
| [D19](CITATIONS.md#d19) | [Fractal samples of critical planar spins](output/pdf/sampling-en.pdf) | [在分形上取样临界自旋](output/pdf/sampling-zh.pdf) | [TeX](papers/sampling/main.tex) |
| [D31](CITATIONS.md#d31) | [The cost of random pinning near criticality](output/pdf/pinning-en.pdf) | [随机钉扎的压强与磁化损失](output/pdf/pinning-zh.pdf) | [TeX](papers/pinning/main.tex) · [Checks](checks/pinning/) |

## E · Correlation matrices and boundary data · 关联矩阵与边界信息

In the critical zero-field Ising model on the square-lattice half-plane with a [free boundary](output/pdf/layer-spectrum-en.pdf), take the same fixed nonzero real combination of the first J spin layers at both ends. Its correlation along the boundary has an exponent in **{1, 5, …, 4J−3}**. Two layers suffice for 5 and three for 9. **For four layers the attainable exponents are exactly 1, 5 and 9.** Tuning the one-particle term to exponent 13 leaves a positive three-particle term with exponent 9. [Four-layer proof](papers/layer-spectrum/four.tex) · [Exact check](checks/layer-spectrum/four_layers.py)

在临界零场的正方格 Ising 半平面上，从[自由边界](output/pdf/layer-spectrum-zh.pdf)起取前 J 层自旋，两端固定使用同一组实系数（不全为零）。沿边界方向的自关联衰减指数属于 **{1, 5, …, 4J−3}**。两层可以实现指数 5，三层可以实现指数 9。**前四层的可达指数恰为 1、5、9。** 即使把单粒子项调到指数 13，三粒子项仍以指数 9 给出正的首项。[四层证明](papers/layer-spectrum/four.tex) · [精确复算](checks/layer-spectrum/four_layers.py)

| ID | English PDF | 中文 PDF | Source · 源码 |
| --- | --- | --- | --- |
| [E20](CITATIONS.md#e20) | [Exact ranks of reflected spin windows](output/pdf/grid-en.pdf) | [镜像窗口的精确秩](output/pdf/grid-zh.pdf) | [TeX](papers/grid/main.tex) · [Checks](checks/grid/) |
| [E21](CITATIONS.md#e21) | [Spin combinations near a free boundary](output/pdf/layer-spectrum-en.pdf) | [自由边界附近的层组合](output/pdf/layer-spectrum-zh.pdf) | [TeX](papers/layer-spectrum/main.tex) · [Checks](checks/layer-spectrum/) |
| [E22](CITATIONS.md#e22) | [Approximating a critical correlation by chains](output/pdf/power-rank-en.pdf) | [逼近临界关联需要多少条链？](output/pdf/power-rank-zh.pdf) | [TeX](papers/power-rank/main.tex) · [Checks](checks/power-rank/) |
| [E23](CITATIONS.md#e23) | [Two-matrix error at criticality](output/pdf/critical-matrix-en.pdf) | [临界压强的双矩阵误差](output/pdf/critical-matrix-zh.pdf) | [TeX](papers/critical-matrix/main.tex) · [Lean 4](lean/) · [Checks](checks/critical-matrix/) |
| [E24](CITATIONS.md#e24) | [Boundary runs and renewal equations](output/pdf/renewal-en.pdf) | [边界连续段与更新方程](output/pdf/renewal-zh.pdf) | [TeX](papers/renewal/main.tex) |
| [E32](CITATIONS.md#e32) | [Spectra of the critical square and its centre line](output/pdf/bulk-spectrum-en.pdf) | [临界方格的体内谱与中心截线谱](output/pdf/bulk-spectrum-zh.pdf) | [TeX](papers/bulk-spectrum/main.tex) · [Checks](checks/bulk-spectrum/) |
| [E33](CITATIONS.md#e33) | [Row ranks on long Ising strips](output/pdf/strip-rank-en.pdf) | [自由长条带的单行秩与联合秩](output/pdf/strip-rank-zh.pdf) | [TeX](papers/strip-rank/main.tex) · [Checks](checks/strip-rank/) |

## References and versions · 引文与版本

The ID beside each title opens a note on its sources and limitations. The [citation index](catalogue/references.tsv) lists the source lines for each bibliography entry and its uses. For citations to this collection, please use the full title on the paper, the language and the revision you consulted.

点击编号可查看各篇依赖的工作和结论的适用范围。[引文索引](catalogue/references.tsv)列出了每条书目和引用该文献的源码位置。引用本辑时，建议写明论文首页的完整标题、语种和所用版本。
