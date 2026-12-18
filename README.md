# The square-lattice Ising model in a field

Research manuscripts for independent review. Each paper contains its own assumptions, proofs, references and limitations. The Chinese and English editions share the same mathematics and numbering.

| Question | Main result in the manuscript | Editions | Source |
| --- | --- | --- | --- |
| How well can two matrices approximate the pressure? | Strict growth at every matrix size. At fixed nonzero real field the optimal error is $\exp[-\Theta((\log D)^2)]$. | [English](output/pdf/matrices-en.pdf) · [中文](output/pdf/matrices-zh.pdf) | [TeX](paper/matrices/main.tex) |
| How does the first periodic Lee–Yang zero approach the edge? | The logarithmic error is at most $C(\log N/N)^2$ near criticality, with $N$ the side in correlation lengths. | [English](output/pdf/edge-en.pdf) · [中文](output/pdf/edge-zh.pdf) | [TeX](paper/edge/main.tex) |
| Can positive weights on one-dimensional chains reproduce the equation of state? | Yes for $0<e^{-2K}\le 1/4$. No for $0.56054\le e^{-2K}<1$. The intervening range remains open here. | [English](output/pdf/chains-en.pdf) · [中文](output/pdf/chains-zh.pdf) | [TeX](paper/chains/main.tex) |
| Can a polynomial relate mixed derivatives of the pressure? | Algebraic independence on open sets at positive coupling and field, with separate hypotheses for restriction to a line. | [English](output/pdf/mixed-en.pdf) · [中文](output/pdf/mixed-zh.pdf) | [TeX](paper/mixed/main.tex) |
| Which strong-field coefficients have a fixed sign? | Coefficientwise inequalities in $\operatorname{sech}^2 h$, a majority representation, and comparisons for double covers. | [English](output/pdf/positive-en.pdf) · [中文](output/pdf/positive-zh.pdf) | [TeX](paper/positive/main.tex) |
| What controls the change of correlation length and the error on a cylinder? | A transverse moment bounds the change in inverse correlation length. At a fixed positive field the cylinder corrections have the axial exponential rate. | [English](output/pdf/paths-en.pdf) · [中文](output/pdf/paths-zh.pdf) | [TeX](paper/paths/main.tex) |
| How much work is needed for a coefficient?  | A sparse cut algorithm uses $2^{O(\sqrt n)}$ operations through order $n$. The tensor lower bound concerns the full array of site probes. | [English](output/pdf/blocks-en.pdf) · [中文](output/pdf/blocks-zh.pdf) | [TeX](paper/blocks/main.tex) |
| What do the two temperature endpoints determine? | Perpendicular cylinder expansions with rigorous error intervals, extremal analytic curves and a low-temperature comparison with fixed-temperature moment constraints. | [English](output/pdf/axial-en.pdf) · [中文](output/pdf/axial-zh.pdf) | [TeX](paper/axial/main.tex) |
| How do random positions and shared signs change the field response? | Quenched losses, second moments, the pressure of two coupled layers and a strict amplitude inequality in terms of a neutral gas. | [English](output/pdf/sampling-en.pdf) · [中文](output/pdf/sampling-zh.pdf) | [TeX](paper/sampling/main.tex) |
| How does the first imaginary-field zero approach the matching limit? | Graph-uniform estimates, the first temperature correction to path-tree moments and certified real-field quadrature. | [English](output/pdf/spectral-en.pdf) · [中文](output/pdf/spectral-zh.pdf) | [TeX](paper/spectral/main.tex) |
| What controls the nearest zero with plus boundary and real-field approximation errors? | A surface threshold for ordered squares, explicit noncritical Gevrey bounds, critical tail matching and a temperature modulus. The joint scaling profile is conditional. | [English](output/pdf/uniform-en.pdf) · [中文](output/pdf/uniform-zh.pdf) | [TeX](paper/uniform/main.tex) |
| How much zero-field information determines an activity polynomial? | Borel reconstruction at low temperature, finite-precision recovery at a chosen coupling and a complex temperature disk for all real activities in [0,1]. | [English](output/pdf/reconstruction-en.pdf) · [中文](output/pdf/reconstruction-zh.pdf) | [TeX](paper/reconstruction/main.tex) |
| How do the two temperature endpoints control corner and row spectra? | Joint orders of minors, a strip uniform across cyclic covers and two endpoint orders at a common storage bound. | [English](output/pdf/endpoints-en.pdf) · [中文](output/pdf/endpoints-zh.pdf) | [TeX](paper/endpoints/main.tex) |
| What does one directional coefficient determine? | Nearest poles, anisotropic mixed derivatives, a large-area band and a summation with error bounds. | [English](output/pdf/directional-en.pdf) · [中文](output/pdf/directional-zh.pdf) | [TeX](paper/directional/main.tex) |
| Which poles survive cancellation in the two directional expansions? | Exact denominators, leading Laurent coefficients, minimal recurrences and finite tensor calculations. | [English](output/pdf/poles-en.pdf) · [中文](output/pdf/poles-zh.pdf) | [TeX](paper/poles/main.tex) |
| How do magnetic responses separate at different orders? | First directional poles, signed amplitudes and joint algebraic independence for independent couplings. | [English](output/pdf/responses-en.pdf) · [中文](output/pdf/responses-zh.pdf) | [TeX](paper/responses/main.tex) |
| What do corner equations and boundary probabilities determine? | A classification under a dense range condition, coefficient algorithms and a renewal equation whose shifted errors recover the bulk correlation length. | [English](output/pdf/corners-en.pdf) · [中文](output/pdf/corners-zh.pdf) | [TeX](paper/corners/main.tex) |
| How much information do endpoints of diagonal strips retain? | The first four-strip error, endpoint algorithms, pressure bounds for arbitrary periods and the second spectral term in a strong field. | [English](output/pdf/diagonal-en.pdf) · [中文](output/pdf/diagonal-zh.pdf) | [TeX](paper/diagonal/main.tex) |
| Can short cylinders determine all directions at a fixed offset? | After an algebraic change of variable each layer has a polynomial numerator of exact degree $7j+2+\lfloor j/4\rfloor$. Five are tabulated. | [English](output/pdf/layers-en.pdf) · [中文](output/pdf/layers-zh.pdf) | [TeX](paper/layers/main.tex) |
| How many pressure coefficients follow from a square of periods? | Width $m$ and $b$ leading layers suffice through $\lfloor(15m-5)/4\rfloor+b$. The paper compares magnetic polynomials with a specified appendix. | [English](output/pdf/window-en.pdf) · [中文](output/pdf/window-zh.pdf) | [TeX](paper/window/main.tex) |
| How many terms can five torus traces cancel? | At common width $m$ the first pressure discrepancy is at degree $3m$. Its coefficient and a disk estimate give intervals for pressure and magnetization at every nonzero real field. | [English](output/pdf/windings-en.pdf) · [中文](output/pdf/windings-zh.pdf) | [TeX](paper/windings/main.tex) |

The papers concern the nearest-neighbor ferromagnet. The variational formula involves an unbounded sequence of finite-dimensional optimizations. A general closed-form solution at nonzero field remains open. The chain paper includes a computer-assisted proof. The verification guide describes the scope of the other calculations.

The project was initiated and directed by [certainpineapple](https://github.com/certainpineapple). AI systems contributed to the proofs, computations, verification programs and writing. See [human and AI contributions](AI_CONTRIBUTIONS.md), [verification and reproduction](VERIFICATION.md) and [citations and related work](CITATIONS.md).

## 二维正方晶格有场 Ising 模型

各篇按数学问题独立成文。上表可直接打开中英文全文。每篇独立给出假设、证明、参考文献与适用范围。

双矩阵公式需要让矩阵维数趋于无穷。链表示只涉及压强与磁化，正权能否覆盖中间温区仍待确定。这里没有给出一般有场模型的闭式解。链表示的区间结论使用计算辅助证明，其他计算的用途见核验说明。各稿均待独立审阅。

[复算与编译说明](VERIFICATION.md) · [引用及文献关系](CITATIONS.md) · [人与 AI 的分工](AI_CONTRIBUTIONS.md)
