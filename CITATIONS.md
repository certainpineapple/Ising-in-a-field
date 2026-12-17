# Sources and method attribution / 文献与方法归属

The following sources concern boundary constructions, tensor calculations, corner spectra and correlations. The links
identify the parts relevant to this project. A source for one ingredient does not establish
later consequences drawn in the manuscript.

| Source | Use and scope |
| --- | --- |
| T. D. Lee and C. N. Yang, [Statistical Theory of Equations of State and Phase Transitions. II. Lattice Gas and Ising Model](https://doi.org/10.1103/PhysRev.87.410) | Circle theorem and the complex-field setting for the ferromagnetic partition function. |
| J. Borcea and P. Brändén, [Lee–Yang Problems and the Geometry of Multivariate Polynomials](https://arxiv.org/pdf/0810.1007#page=5) | The finite-variable contraction used in Lee–Yang theory. We use a proof for the open unit disk. |
| D. Gamarnik and D. Katz, [Sequential cavity method for computing free energy and surface pressure](https://arxiv.org/abs/0807.1551) | Thermodynamic growth from local marginals in a modified sublattice. The specific step equation and its coefficient selection require their own argument. |
| OpenAI, [Arithmetic tensor geometry, “Integrating the cut bounds”](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L483-L511) | Motivation for averaging a cost over cuts. That argument integrates logarithmic ranks over projected thresholds. Here we average monomial degrees of minors over discrete paths. |
| K. Okunishi, Y. Hieida and Y. Akutsu, [Universal asymptotic eigenvalue distribution of density matrices and the corner transfer matrices in the thermodynamic limit](https://arxiv.org/abs/cond-mat/9810239) | The log-squared scale for integrable examples and numerical evidence in other models. The finite-field estimates here require separate bounds. |
| G. Pisier, [Operator spaces and similarity problems, p. 440](https://emis.de/ft/10109#page=12) | Matrix norms defining the operator Hilbert space. The specific linear map and the thermodynamic formula are derived here. |
| Y.-b. Chan and A. Rechnitzer, [Accurate lower bounds on two-dimensional constraint capacities from corner transfer matrices](https://personal.math.ubc.ca/~andrewr/pubs/ctm_lb.pdf) | An example of using matrix-product trial vectors and a Rayleigh quotient for a growth rate. |
| J. L. Lebowitz and O. Penrose, [Decay of Correlations](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.31.749) | Exponential decay via a zero-free fugacity region for systems with a symmetric transfer matrix. |
| J. Fröhlich and P.-F. Rodriguez, [On cluster properties of classical ferromagnets in an external magnetic field](https://arxiv.org/abs/1512.05707) | Clustering in a nonvanishing uniform field. The manuscript derives its finite graph sum estimate separately. |

## 中文说明

李–杨定理给出复场零点的约束。多变量收缩可在开单位圆盘上直接证明。利用修改后的子格上局部边缘概率求自由能的方法见 Gamarnik 与 Katz。OpenAI 的切割积分启发了本文对路径取平均的论证。此处每一层要控制的是子式中单项式的活度次数。角谱随序号对数平方衰减的尺度已有文献依据，文中的有场证明单独给出。

关于非零场连通关联的指数衰减，见 Lebowitz 与 Penrose、Fröhlich 与 Rodriguez 的结果。本文给出的球外协方差总和估计从有限图上的配分函数恒等式另行推导。
