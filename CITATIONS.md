# Sources and scope · 文献与结论范围

The notes below identify a few inputs and the question addressed in each paper. The links use local bibliography keys. The [full index](catalogue/references.tsv) locates 496 entries across 34 papers, including repeated sources, at their definitions and uses in the TeX files. B07 also cites an unpublished project note. For precise hypotheses and proof dependencies see the manuscripts.

下列短注列出各篇的主要文献和讨论范围，链接名沿用各篇的引文键。[完整索引](catalogue/references.tsv)给出 34 篇中 496 条书目及正文引用的源码位置，同一文献在不同论文中分别计数。B07 含一条未发表的项目笔记。完整假设和证明所依赖的结果见各篇正文。

## Two points of attribution · 两处文献说明

**A01 and A06.** For the [1976 paper by Bessis, Drouffe and Moussa](https://doi.org/10.1088/0305-4470/9/12/015), the historical account follows [Moussa (1983), pp. 315–316 and Ref. 7](https://www.numdam.org/article/AIHPA_1983__38_4_309_0.pdf#page=8). We did not consult the full 1976 text. The divisibility statement for even coordination is [equation (43) on p. 316](https://www.numdam.org/article/AIHPA_1983__38_4_309_0.pdf#page=9).

关于 1976 年强场矩展开的历史归属，本文依据 Moussa 1983 年原刊第 315–316 页和参考文献 7，未直接查阅 1976 年论文全文。偶配位数时的整除性见第 316 页式（43）。

**A02.** [Luo and Tian, p. 16 and Ref. 49](https://arxiv.org/pdf/2611.08033v1#page=16) announce a treatment of the remaining higher-dimensional fugacities. A02 follows that outline and explains how the argument extends equations (34) and (47) of the same paper, [arXiv:2611.08033v1](https://arxiv.org/abs/2611.08033v1). It also uses the linearization step in [Li, Li, Qi and Sun, §2.4 and Lemma 3.7](https://arxiv.org/abs/2612.02396) and discusses Theorems 6.6 and 6.8 of their [field manuscript](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf).

Luo 与 Tian 在[第二篇论文](https://arxiv.org/abs/2611.08033v1)的第 16 页和参考文献 49 中预告了对高维剩余逸度的处理。A02 沿用该思路，说明如何推广该文的式（34）和式（47），并注明 Li、Li、Qi 和 Sun 第 2.4 节及引理 3.7 中的线性化步骤和外场稿定理 6.6、6.8 的适用范围。

## A01

[Bracketing the transition from one coefficient](output/pdf/interval-en.pdf) · [由单个系数多项式估计临界点](output/pdf/interval-zh.pdf) · [TeX](papers/interval/main.tex)

Earlier work gives the high-field moments and a one-sided estimate. A01 uses the order-N temperature polynomial to bracket the critical coupling in dimensions three and higher. Its explicit constants limit numerical precision at small N.

已有工作给出强场矩和单侧估计。A01 用第 N 阶的温度多项式给出三维及以上临界耦合的双侧区间，四维含对数修正。显式常数较大，低阶结果不足以确定三维临界点的精确小数。

[BDM](https://doi.org/10.1088/0305-4470/9/12/015) · [Mou](https://www.numdam.org/article/AIHPA_1983__38_4_309_0.pdf) · [Li](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf) · [LMX](https://arxiv.org/abs/2612.27027v1) · [Huang](https://hexagonmath.org/2612.01421v1)

## A02

[Mixed derivatives and spectral representations](output/pdf/algebra-en.pdf) · [混合偏导与谱表示](output/pdf/algebra-zh.pdf) · [TeX](papers/algebra/main.tex)

The fixed-field argument follows the higher-dimensional approach announced by Luo and Tian. Li, Li, Qi and Sun treat differential transcendence in the field at a transcendental thermal weight. The mixed-derivative theorem in A02 lets the coupling parameters and nonzero field vary jointly. A separate result concerns differential transcendence in the common coupling scale at fixed nonzero dimensionless field in three dimensions with positive rational coupling ratios. It makes no priority claim for the approach or overlapping results.

固定场部分沿用 Luo 与 Tian 预告的高维思路。Li、Li、Qi 和 Sun 已研究热权重为超越数时关于外场的微分超越性。A02 中混合偏导的代数独立性定理要求耦合参数与非零外场共同变化。另一个结果讨论三维中固定非零无量纲外场、各方向耦合比为正有理数时对公共耦合尺度的微分超越性。对这一路线和可能重合的结论均不主张优先权。

Moussa gives the classical moment and Stieltjes formulas on pp. 314–315. A02 asks how many reference measures are needed to recover the Lee–Yang measure and a finite list of coupling derivatives by a specified linear procedure. It also studies the rank of the frequencies in logarithmic integrals and the limits of fitting field responses with a fixed definable family.

Moussa 在原刊第 314–315 页给出经典的矩表示和 Stieltjes 表示。A02 考察在指定的线性重建规则下，恢复 Lee–Yang 测度及其有限阶耦合导数至少需要几个基准测度。另讨论对数积分中的频率秩和用固定可定义族拟合外场响应的限制。

[LT1](https://arxiv.org/abs/2610.20569v1) · [LT2](https://arxiv.org/abs/2611.08033v1) · [LT2 (2)](https://arxiv.org/pdf/2611.08033v1#page=16) · [Li0](https://arxiv.org/abs/2612.02396) · [LiH](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf) · [Mixed](https://github.com/certainpineapple/Ising-in-a-field/blob/c03c196590d1fe884257690859237d558f2b5201/output/pdf/mixed-en.pdf) · [Tu](https://arxiv.org/abs/2611.37518)

[Ost](https://arxiv.org/abs/2211.02088) · [Vis](https://doi.org/10.1103/PhysRevE.95.062138) · [Doub](https://doi.org/10.1017/S0004972710000031) · [Moussa](https://www.numdam.org/article/AIHPA_1983__38_4_309_0.pdf#page=7) · [vdD](https://doi.org/10.2307/2274572) · [EK](https://arxiv.org/abs/2002.07739) · [Rand](https://arxiv.org/abs/1303.4419) · [Kaiser](https://doi.org/10.1007/s00208-024-02802-2) · [Speis](https://doi.org/10.1515/crll.1999.508.189) · [LS](https://arxiv.org/abs/math/0602196)

[A25](#a25) treats elementary kernels with unbounded oscillatory arguments and a separate low-temperature obstruction. The finite Fourier support assumption in A02 is essential to the comparison.

[A25](#a25) 讨论含无界振荡自变量的初等积分核，另给出低温下的表示限制。比较两稿时须保留 A02 的有限 Fourier 支集假设。

## A03

[Winding rank and cyclic covers](output/pdf/covers-en.pdf) · [绕行秩与多素数覆盖](output/pdf/covers-zh.pdf) · [TeX](papers/covers/main.tex)

Starting from the helical lattice method of Bhanot and collaborators, A03 combines cyclic covers by winding rank. The comparison bounds the number of sheets per cover. Total running time is a separate question.

沿用 Bhanot 等的螺旋格消圈方法，按绕行秩组合多张循环覆盖。比较限制每张覆盖的层数，总计算成本仍需另行分析。

[BCL](https://arxiv.org/pdf/hep-lat/9206020) · [BCH](https://arxiv.org/pdf/hep-lat/9303002) · [BCH (2)](https://doi.org/10.1103/PhysRevE.49.2445) · [Ler](https://arxiv.org/pdf/math/0401001) · [Bacher](https://arxiv.org/pdf/1102.2708)

## A04

[Rooted coefficients on rings of split graphs](output/pdf/rings-en.pdf) · [拆点环接后的逐点系数](output/pdf/rings-zh.pdf) · [TeX](papers/rings/main.tex)

Watanabe gives the ring construction, trace and first zero. A04 compares individual sites and coefficient orders under changes in ring length. Strict increase at sufficiently high orders requires a simple cycle using both sides of the split. Without such a cycle, every coefficient is independent of the number of copies. The general covering problem remains open.

环接构造、迹和首零见 Watanabe。A04 对不同环长逐点逐阶作比较，足够高阶的严格不等式要求原图存在同时经过拆点两侧的简单圈。若没有这样的圈，各阶系数均与份数无关。一般覆盖问题仍然开放。

[Wat](https://arxiv.org/pdf/2612.02542v1) · [old](https://github.com/certainpineapple/Ising-in-a-field/blob/c03c196590d1fe884257690859237d558f2b5201/paper/positive/replicas.tex) · [old (2)](https://github.com/certainpineapple/Ising-in-a-field/blob/c03c196590d1fe884257690859237d558f2b5201/paper/positive/covers.tex) · [Corr](https://arxiv.org/pdf/2611.09151)

## A05

[Finite information in positive chain mixtures](output/pdf/chain-width-en.pdf) · [正链混合中的有限信息](output/pdf/chain-width-zh.pdf) · [TeX](papers/chain-width/main.tex)

A05 uses Jha’s chain representation and results on moment spaces to compare magnetization and pressure uncertainties. Bounds depend on assumptions on the reference measure. Extremizers need not describe lattice models.

利用 Jha 的链表示和矩空间理论，比较有限信息下磁化与压强的不确定度。界依赖参考测度的条件，极值测度未必对应真实晶格。

[Jha](https://arxiv.org/abs/2504.18744) · [DS](https://arxiv.org/abs/1306.4872) · [axial](https://github.com/certainpineapple/Ising-in-a-field/blob/c03c196590d1fe884257690859237d558f2b5201/paper/axial/moments.tex) · [chains](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/chains)

## A06

[Can the coefficients obey an algebraic recurrence?](output/pdf/recurrence-en.pdf) · [割边数与代数递推](output/pdf/recurrence-zh.pdf) · [TeX](papers/recurrence/main.tex)

A06 asks about algebraic recurrences in the coefficient index. A moving-pole argument gives obstructions for symbolic or fixed transcendental bond weights, including Cartesian products of infinite transitive graphs under the stated hypotheses. Specialization to algebraic weights remains open.

研究系数阶数上的代数递推。移动极点论证适用于符号键权或固定超越键权，涵盖满足文中条件的无限传递图的笛卡尔积。指定代数键权的情形仍待解决。

[BDM](https://doi.org/10.1088/0305-4470/9/12/015) · [Mou](https://www.numdam.org/article/AIHPA_1983__38_4_309_0.pdf) · [LiField](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf) · [BLPS](https://rdlyons.pages.iu.edu/pdf/invar.pdf) · [HJL](https://arxiv.org/abs/math/0008191) · [Cad](https://doi.org/10.1007/s00224-021-10046-9) · [Bez](https://doi.org/10.1016/S0012-365X%2899%2900013-8) · [AB](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/99.pdf)

## A25

[Elementary integrals for the Ising pressure](output/pdf/integrals-en.pdf) · [Ising 压强的初等积分表示](output/pdf/integrals-zh.pdf) · [TeX](papers/integrals/main.tex)

The paper builds on the integer encoding of [March](https://doi.org/10.1134/S1990478907030106) and [PS](https://arxiv.org/abs/2407.12928v1), controlled limits in [CO](https://fsw01.bcc.cuny.edu/kerry.ojakian/ResearchPages/Papers/campOjak2007.pdf), and rounding and shifted grids in [BGP](https://arxiv.org/abs/1602.00546v3) and [BGP2](https://arxiv.org/abs/1609.08059v3). The integrals retain the cost of the underlying counting. The critical-value construction uses the finite-set criteria of [DCT](https://arxiv.org/abs/1502.03050v3) with the [correction](https://doi.org/10.1007/s00220-018-3118-8). It gives no practical rate for locating the transition.

论文采用已有的整数编码、受控极限、解析舍入和错位网格方法。积分仍保留原有计数的计算代价。临界量部分使用 Duminil-Copin 和 Tassion 的有限集判据及正式勘误，没有给出定位相变的实用收敛速度。

The one-field argument uses [Isakov](https://doi.org/10.1007/BF01210832) and [Soufflet](https://doi.org/10.1007/s005740200005). The results on powers and logarithms draw on [CCRS](https://arxiv.org/abs/2304.04538v3) and [CMS](https://arxiv.org/abs/2507.06142v1). For the comparison at several fields, earlier work on strong analytic transcendence includes [RSS, Theorem 2.4′](https://arxiv.org/pdf/math/0505073v2#page=7) and the [Euler series example in LMS](https://ems.press/content/serial-article-files/39070#page=24). A25 uses the two-sided growth estimate to separate scales even when the shared parameters are refitted. At each fixed sufficiently low temperature in dimension at least three the pressure is definable in a larger structure, using the sector estimates of Isakov and the [multisummable structure of van den Dries and Speissegger](https://doi.org/10.1112/S0024611500012648). See [Friedli, p. 115](https://botafogo.saitis.net/pdfs/these_2784_friedli.pdf#page=123) on Borel reconstruction.

单场论证采用 Isakov 和 Soufflet 的结果，幂与对数部分使用 CCRS 与 CMS 的定理。多场取样的先例包括 RSS 的强解析超越性定理与 LMS 的 Euler 级数例子。A25 用双侧增长界区分多个尺度，允许每组数据重拟合共用参数。在三维及以上固定充分低温时，Isakov 的扇形估计还给出压强在更大的多重可和结构中的可定义性。Friedli 已讨论 Borel 重构。

The fixed-factor test uses [Marker–Steinhorn](https://doi.org/10.2307/2275260) and [VC density](https://arxiv.org/pdf/1109.5438#page=4). For predictors taking one field at a time see also [Matoušek, Theorem 4](https://doi.org/10.1007/s00454-003-2859-z). Assuming the critical estimates in [B08](#b08), a single frame realizes any prescribed interval [a,b] with 0 < a < b ≤ 1 for four synchronized double-logarithmic slopes. Five response tests can share the same integer samples for a fixed finite set of predictor families. The samples can depend on the families and the factor. The separate integral construction uses geometric data and its stated encoding hypotheses. See [A01](#a01) for critical bounds and [A02](#a02) for finite Fourier support and generic field tuples.

固定倍数检验采用 Marker–Steinhorn 定理与 VC 密度界。逐个外场读取的预测式也可用 Matoušek 的刺穿定理处理。以 [B08](#b08) 的临界估计为前提，同一张外框图可使四个二次对数斜率同步扫过任意给定的聚点区间 [a,b]，其中 0 < a < b ≤ 1。给定有限多个预测族，五种检验可共用一组整数样本。样本可依赖于这些族和目标倍数。积分构造另用几何数据和文中的编码条件。临界点定量界见 [A01](#a01)，有限 Fourier 支集与一般位置场组见 [A02](#a02)。

[BH](https://www.numdam.org/item/AIHPB_1997__33_5_531_0.pdf) · [IT](https://arxiv.org/abs/cond-mat/9406035) · [KT](https://arxiv.org/abs/cond-mat/9604038) · [GGN](https://arxiv.org/abs/1904.10645v3)

## A30

[How many terms recover a critical correlation?](output/pdf/recovery-en.pdf) · [恢复临界关联需要多少阶？](output/pdf/recovery-zh.pdf) · [TeX](papers/recovery/main.tex)

The nonnegative connected expansion and the planar magnetic scaling limit are inputs. We study how its mass is distributed over orders at a fixed separation and over distances at a fixed cutoff. In the plane the order quantiles grow like the distance to the power 15/4. The three-dimensional conclusions depend on the specified scaling results in recent preprints. The quantiles describe direct summation in this variable.

连通关联的非负展开和平面磁场标度极限取自前人。这里求固定间距时阶数的极限分布，以及固定截断时距离的分布。平面上的阶数分位数按距离的 15/4 次幂增长。三维结论以近期预印本的相应标度结果为前提。阶数只衡量该变量下的直接求和。

[Mou](https://www.numdam.org/article/AIHPA_1983__38_4_309_0.pdf) · [BDM](https://doi.org/10.1088/0305-4470/9/12/015) · [Li](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf) · [CJN1](https://arxiv.org/abs/1707.02668) · [CJN2](https://arxiv.org/abs/1709.00582) · [CJN3](https://arxiv.org/abs/1910.12742) · [Hua](https://hexagonmath.org/2612.02399v2) · [Goel](https://hexagonmath.org/2612.03270v2) · [LMX](https://arxiv.org/abs/2612.27027v1) · [Voss](https://tcms.org.ge/Journals/ASETMJ/Volume2/Xpapers/tmj2_3.nohyperref.pdf)

## B07

[Isoperimetry and the onset of percolation](output/pdf/profiles-en.pdf) · [等周下界能否保证渗流？](output/pdf/profiles-zh.pdf) · [TeX](papers/profiles/main.tex)

The summability criterion is due to earlier work, including Hartarsky, Severo and Teixeira. B07 constructs induced lattice subgraphs for the converse question under a monotonicity condition and a strict power bound on the profile. The endpoint power is outside the construction.

可和性充分条件沿用 Hartarsky、Severo 和 Teixeira 等的结果。B07 在固定维格点诱导子图上构造反向例，要求给定下界非减且增长幂严格低于格点等周幂。端点情形仍未解决。

[add](https://static1.squarespace.com/static/61b5e1b9ddf3e57d12157290/t/6a1869ce7b81f477514138d8/1779984846718/addbeterwak%2Bpdf.pdf) · [hst](https://arxiv.org/abs/2609.07768v1) · [dss](https://arxiv.org/abs/2107.09243) · [hag](https://doi.org/10.1239/aap/1013540021) · [carpets](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/carpets) · [notes (unpublished)](papers/profiles/main.tex#L265)

## B08

[Critical correlations on carpets of growth exponent one](output/pdf/critical-en.pdf) · [增长指数一的临界地毯](output/pdf/critical-zh.pdf) · [TeX](papers/critical/main.tex)

Earlier work treats ordering on wedges and carpets. B08 gives examples of different critical decay laws at the same volume growth exponent one. The statements for all pairs, typical roots and averages have different hypotheses.

楔形与地毯图上的正温有序已有先例。B08 构造体积增长指数同为一、临界衰减规律不同的最近邻模型。全点对、典型根和空间平均的结论各有适用条件。

[base](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/carpets) · [vez](https://arxiv.org/abs/cond-mat/0212497) · [hut](https://arxiv.org/abs/2007.15625)

## B09

[The magnetization jump on variable frames](output/pdf/jump-en.pdf) · [变倍率外框上的磁化跳跃](output/pdf/jump-zh.pdf) · [TeX](papers/jump/main.tex)

The inverse-square chain has a long history, including the critical equality in Bhattacharya’s preprint. B09 examines a long-range interaction on variable frames under a specified divergence condition. Magnetization here is the right field derivative of pressure.

反平方整链已有跳跃不等式，Bhattacharya 的预印本已给出临界等式。B09 研究变倍率外框上按体积尺度定义的长程作用，要求指定级数发散。磁化按压强在零场的右导数定义。

[ACCN](https://doi.org/10.1007/BF01022985) · [IN](https://uva.theopenscholar.com/files/john-imbrie/files/intermediatephase.pdf) · [DGT](https://arxiv.org/pdf/2011.04642v2) · [Wang](https://arxiv.org/pdf/2611.41391v1) · [Bhat](https://arxiv.org/pdf/2610.36131v1) · [frames](https://github.com/certainpineapple/Ising-in-a-field/blob/c03c196590d1fe884257690859237d558f2b5201/output/pdf/carpets-en.pdf)

## B10

[Weighted cuts and uniform order](output/pdf/cohesion-en.pdf) · [加权割与一致有序](output/pdf/cohesion-zh.pdf) · [TeX](papers/cohesion/main.tex)

B10 weights a cut by connectivity on either side. With a uniform lower bound on cut capacity the resulting criterion concerns a positive lower bound over all roots, a stronger requirement than ordering at a selected point.

借助已有割集和等周判据，按割两侧的连通概率赋权。在割容量有统一下界时，考察所有根都具有共同正下界的有序性。指定点有序的要求较弱。

[EST](https://doi.org/10.1017/fmp.2025.10011) · [EST (2)](https://arxiv.org/abs/2412.04539v2) · [HST](https://arxiv.org/abs/2609.07768v1) · [JLS](https://arxiv.org/abs/2610.26419v1)

## B11

[Ordering near the boundary of hyperbolic balls](output/pdf/balls-en.pdf) · [双曲球边缘的相变](output/pdf/balls-zh.pdf) · [TeX](papers/balls/main.tex)

B11 relates the free and wired random-cluster thresholds near the boundary of regular hyperbolic balls to the uniqueness threshold on the full tiling. The cluster weight is two and the root stays a bounded depth from the boundary.

从 Benjamini 的图极限问题出发，比较正则双曲球边缘的自由和接线随机簇阈值与完整镶嵌的唯一性阈值。限定簇权为二，根到边界的距离有界。

[Ben](https://arxiv.org/abs/1707.08544) · [HJL](https://arxiv.org/abs/math/0008191) · [Hut](https://arxiv.org/abs/2007.15625)

## B26

[Long-range order on square frames](output/pdf/radial-order-en.pdf) · [变倍率外框上的长程有序判据](output/pdf/radial-order-zh.pdf) · [TeX](papers/radial-order/main.tex)

We adapt crossing and density arguments for long-range chains to square frames with varying ratios. In the regime where the nearest-neighbour series criterion fails, a weighted logarithmic average gives a test for positive-temperature order for nonincreasing radial interactions under the stated envelope. The jump identity for sparse increases also uses [B09](#b09). A matching upper bound for general oscillating tails is open.

将长程链的横穿和密度估计用于变倍率外框。在最近邻不能有序且满足指定上界的情形，给出非增径向作用的加权对数平均判据。稀疏增大的跳跃等式还用到 [B09](#b09)。一般振荡尾的匹配上界仍待解决。

[Wang](https://arxiv.org/pdf/2611.41391v1) · [HST](https://arxiv.org/pdf/2609.07768v1) · [ACCN](https://doi.org/10.1007/BF01022985) · [Bhat](https://arxiv.org/pdf/2610.36131v1) · [frames](https://github.com/certainpineapple/Ising-in-a-field/blob/c03c196590d1fe884257690859237d558f2b5201/output/pdf/carpets-en.pdf) · [jump](https://github.com/certainpineapple/Ising-in-a-field/blob/45f736de7b42e15240a37036c8fe16dc5c562d6e/output/pdf/jump-en.pdf)

## B27

[Rim width and critical temperature](output/pdf/rim-width-en.pdf) · [外框宽度与临界温度](output/pdf/rim-width-zh.pdf) · [TeX](papers/rim-width/main.tex)

Channels and wedges provide precedents for the competition between width and logarithmic length. We estimate the transition for repeated passages in a cell-centred carpet, uniformly in the iteration depth. Coexistence, uniform magnetization and the right pressure derivative are treated separately. The one-row endpoint family lies outside the moment hypothesis of [B08](#b08).

通道和楔形图已有宽度与长度对数相竞争的研究。这里估计格心地毯上多尺度重复通道的临界温度，误差对迭代深度一致。相共存、一致正磁化和压强右导数分别处理。单排外框的端点族不满足 [B08](#b08) 的矩条件。

[VE](https://arxiv.org/abs/cond-mat/0212497v2) · [HW](https://arxiv.org/abs/math/0610583v2) · [AM](https://arxiv.org/abs/1707.00458v1) · [AY](https://arxiv.org/abs/1808.07525v1) · [CC](https://doi.org/10.1088/0305-4470/19/15/026) · [DM](https://arxiv.org/abs/2011.15090v1) · [DT](https://arxiv.org/abs/1502.03050v3) · [HST](https://arxiv.org/abs/2609.07768v1) · [B08](https://github.com/certainpineapple/Ising-in-a-field/blob/45f736de7b42e15240a37036c8fe16dc5c562d6e/output/pdf/critical-en.pdf)

## B28

[Equal pressures and flip energies, different Gibbs states](output/pdf/pressure-states-en.pdf) · [相同压强与最低翻转能，不同相结构](output/pdf/pressure-states-zh.pdf) · [TeX](papers/pressure-states/main.tex)

Local and averaged order can differ on general graphs. Widening wedges already illustrate the distinction. We match the full pressure along every Følner sequence and the minimum flip energy at every volume on square-lattice subgraphs with different coexistence behaviour. At a fixed site of a graph with a unique Gibbs state, high derivatives can grow rapidly. Low-energy contours are treated in [B34](#b34) with a separate construction.

一般图的局部有序与平均有序可以分离，扩张楔形图已有相关机制。这里在相共存性质不同的方格子图上，同时匹配沿任意 Følner 序列的全压强和逐体积的最低翻转能。零场态唯一的图上，固定点磁化的高阶导数仍能快速增长。低能畴壁见另一构造 [B34](#b34)。

[Hag](https://doi.org/10.1239/aap/1013540021) · [Vez](https://arxiv.org/pdf/cond-mat/0306167v2) · [Wedge](https://doi.org/10.1088/0305-4470/19/15/026) · [ACCN](https://www.math.ucla.edu/~lchayes/lchayes_website_folder/v_old_publications_folder/accn.pdf) · [Pog](https://arxiv.org/pdf/1304.0945v3) · [EST](https://arxiv.org/pdf/2412.04539) · [HST](https://arxiv.org/pdf/2609.07768) · [Wat](https://arxiv.org/pdf/2612.02542v1)

## B29

[Graph balls and geodesic disks in hyperbolic tilings](output/pdf/ball-moments-en.pdf) · [双曲镶嵌的图球与测地盘](output/pdf/ball-moments-zh.pdf) · [TeX](papers/ball-moments/main.tex)

For free graph balls in regular hyperbolic tilings the smaller volume controls a logarithmic cut bound. We compare the uniform-root limits for graph balls and geodesic disks, then study averaged high-field coefficients. Including full-lattice coefficients uses [A06](#a06). Fixed transcendental and algebraic weights have different conclusions. The small-field application invokes [B11](#b11).

对正则双曲镶嵌的自由图球，按割的较小一侧体积给出对数阶界。比较图球和测地盘的均匀根极限，再研究平均强场系数。加入完整格系数时用到 [A06](#a06)。固定超越键权和代数键权的结论有别。小场应用另用 [B11](#b11)。

[Ben](https://arxiv.org/abs/1707.08544) · [BKMP](https://arxiv.org/abs/math/0308284) · [HJL](https://arxiv.org/abs/math/0008191) · [DJR](https://arxiv.org/abs/2504.14080) · [A06](https://github.com/certainpineapple/Ising-in-a-field/tree/45f736de7b42e15240a37036c8fe16dc5c562d6e/papers/recurrence) · [B11](https://github.com/certainpineapple/Ising-in-a-field/tree/45f736de7b42e15240a37036c8fe16dc5c562d6e/papers/balls) · [Mou](https://www.numdam.org/article/AIHPA_1983__38_4_309_0.pdf)

## B34

[Common low-energy contours and different local responses](output/pdf/contour-response-en.pdf) · [相同的低能畴壁与不同的局部响应](output/pdf/contour-response-zh.pdf) · [TeX](papers/contour-response/main.tex)

Wedges and percolation on growing boxes already illustrate failures of familiar implications on nontransitive graphs. We keep the locations and edges of every rooted contour within a specified energy window and vary local response. The window grows with the enclosed area. The comparison neither matches all cutsets nor identifies the finite partition polynomials. For minima over unrestricted spin sets see [B28](#b28).

楔形图和逐级增长的方块渗流已有非传递图上的反常现象。这里保留指定能窗内每个含根畴壁的位置和边，改变局部响应。共同能窗随围住的面积增大。匹配范围不含全部割集，也不能推出有限配分多项式相同。任意翻转集合的极小值见 [B28](#b28)。

[ACCN](https://www.math.ucla.edu/~lchayes/lchayes_website_folder/v_old_publications_folder/accn.pdf) · [BPT](https://arxiv.org/pdf/1609.07043v3) · [CC](https://arxiv.org/pdf/1002.1227) · [EST](https://arxiv.org/pdf/2412.04539) · [GJWE](https://arxiv.org/pdf/cond-mat/0003441) · [VM](https://pmc.ncbi.nlm.nih.gov/articles/PMC4103701/) · [KG](https://doi.org/10.1088/0305-4470/15/5/005) · [Hin](https://arxiv.org/pdf/cond-mat/0701349)

## C12

[The total response beyond a graph distance](output/pdf/agler-en.pdf) · [有外场时远点的总响应](output/pdf/agler-zh.pdf) · [TeX](papers/agler/main.tex)

Lebowitz and Penrose give a pairwise estimate. C12 studies the sum of distant responses using a multivariable positive kernel. A layer-by-layer improvement holds for maximum degree at most four. Optimality with a fixed coupling bound remains open.

Lebowitz 和 Penrose 已给出单对关联估计。C12 用多变量正核控制远点响应之和，最大度不超过四时可逐层改善。耦合有固定上界时的最优指数仍待研究。

[lp](https://cmsr.rutgers.edu/images/people/lebowitz_joel/publications-archived/55__Alayltic_clustering.pdf) · [fr](https://arxiv.org/abs/1512.05707) · [kn](https://arxiv.org/abs/1008.4560)

## C13

[The shortest network for spin cumulants](output/pdf/trees-en.pdf) · [最短网络和三点关联](output/pdf/trees-zh.pdf) · [TeX](papers/trees/main.tex)

C13 measures a connecting network with the directional two-point norm studied by Ott. In a positive field this yields a proposed exponential upper bound for each fixed cumulant order and equality of rates at order three. Higher orders can exhibit cancellations.

沿用树形衰减方法，以 Ott 研究的两点方向范数度量网络。正场下给出各固定阶累积量的指数上界，三阶可取等。更高阶可能发生抵消。

[DIS](https://doi.org/10.1007/BF01646352) · [AF](https://doi.org/10.1007/BF01011304) · [FFS](https://webspace.science.uu.nl/~ferna107/papers/root.pdf) · [Ott](https://arxiv.org/abs/1810.06869) · [B23](https://github.com/certainpineapple/Ising-in-a-field/blob/c03c196590d1fe884257690859237d558f2b5201/output/pdf/branches-en.pdf)

## C14

[Field derivatives of the directional mass](output/pdf/slopes-en.pdf) · [质量的场导数随方向如何改变？](output/pdf/slopes-zh.pdf) · [TeX](papers/slopes/main.tex)

For a square lattice at fixed positive coupling, C14 examines the field derivative of the directional inverse correlation length. Its angular expansion and minimum use lattice one-norm normalization and a strong positive field.

在固定正耦合的方格上研究逆关联长度的场导数。方向按格点一范数归一，角度展开和极小值的结论适用于强正场。

[Khr](https://www.mathnet.ru/eng/tmf5181) · [Ott](https://arxiv.org/abs/1810.06869v2) · [AK](https://doi.org/10.1103/PhysRevLett.39.1011) · [LW](https://arxiv.org/abs/1212.0478) · [Paths](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/paths) · [Renewal](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/renewal)

## C15

[Transfer spectra at integer mass thresholds](output/pdf/layer-edge-en.pdf) · [整数质量阈值的转移谱](output/pdf/layer-edge-zh.pdf) · [TeX](papers/layer-edge/main.tex)

C15 draws on earlier low-band analysis and the constrained XXZ model. It counts states at fixed integer multiples of the axial mass as circumference and field grow together. Weakly bound pairs contribute to the leading coefficient of this count exactly when exp(−4K) < 1/3. A decaying relative wave alone need not meet the global energy threshold.

借鉴已有的低能带分析和受限 XXZ 模型，在周长与外场同时增大时，计算固定整数倍轴向质量阈值内的态数。当且仅当 exp(−4K) < 1/3 时，计数的首项系数包含弱束缚对的贡献。相对波函数衰减本身不能保证总能量满足全局阈值。

[Kh](https://doi.org/10.1007/BF01018259) · [Bands](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/bands) · [Disp](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/dispersion) · [AB](https://arxiv.org/abs/cond-mat/9904042) · [XXZ](https://arxiv.org/abs/1309.1858) · [Kato](https://www.math.caltech.edu/SimonPapers/R62.pdf)

## C16

[Competing windings on sheared tori](output/pdf/shear-en.pdf) · [剪切环面上的双向交叉](output/pdf/shear-zh.pdf) · [TeX](papers/shear/main.tex)

C16 uses helical cancellation to study competing windings on a sheared torus. The field grows with size. The complex zeros concern a signed combination of pressures.

沿用螺旋格消圈方法，在外场随尺寸增大时比较剪切环面的两种绕行。复零点的对象是带符号的压强组合。

[BC](https://arxiv.org/abs/hep-lat/9303002) · [DF](https://arxiv.org/abs/1610.05082) · [HH](https://arxiv.org/abs/1803.10155) · [Bessel](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/bessel)

## D17

[From the field edge to Fisher zeros](output/pdf/edge-en.pdf) · [从磁场边缘到复温度零点](output/pdf/edge-zh.pdf) · [TeX](papers/edge/main.tex)

D17 uses results on the high-temperature Lee–Yang edge to bound the distance to Fisher zeros at small real field. The density bound applies to fixed open sets containing a full predicted radial segment or an entire upper or lower semicircle centred at the origin, including both endpoints, of radius greater than the predicted radius. The full limiting curve remains open.

由实高温 Lee–Yang 边缘的已有结果，给出小实场下到 Fisher 零点的距离上界及密度下界。该下界适用于包含整条预测径向线段的固定开集，也适用于包含以原点为圆心、半径大于预测值的整个上半圆或下半圆（含两端点）的固定开集。完整极限曲线仍待确定。

[BCS](https://arxiv.org/abs/2609.25348v1) · [ZC](https://github.com/DelicateNorman/pc-90110/blob/61ae587be64d9b4979a72c506d858be47df405fb/proof.md) · [FZ](https://arxiv.org/abs/hep-th/0112167) · [IPZ](https://doi.org/10.1016/0550-3213%2883%2990499-6)

## D18

[Zeros at the Wulff transition](output/pdf/droplet-en.pdf) · [Wulff 过渡处的零点](output/pdf/droplet-zh.pdf) · [TeX](papers/droplet/main.tex)

Real-field peak estimates of Kotecký and Medveď already imply a qualitative fixed-index limit. D18 locates zeros over a growing range and separates distance to the real axis from distance to the origin under plus boundary conditions below the critical temperature.

Kotecký 和 Medveď 的实场峰估计已能推出固定序号的定性极限。D18 在低于临界温度的正边界模型中定位随尺寸增长的一段零点，并区分到实轴和到原点的距离。

[KM](https://www.cts.cuni.cz/~kotecky/publ/KM.pdf) · [BB](https://arxiv.org/abs/math-ph/0304007) · [Lee](https://arxiv.org/abs/cond-mat/9411040) · [IS](https://www.wias-berlin.de/preprint/355/wias_preprints_355.pdf#page=13)

## D19

[Fractal samples of critical planar spins](output/pdf/sampling-en.pdf) · [在分形上取样临界自旋](output/pdf/sampling-zh.pdf) · [TeX](papers/sampling/main.tex)

D19 samples spins on a fractal set in the full critical square lattice. All lattice bonds remain in place. It studies cumulant thresholds and the first zero. At dimension 1/8 the first-zero estimates still differ by a square root of a logarithm.

在完整临界方格上按分形测度取样，保留全部晶格相互作用。D19 研究各阶累积量的维数分界和首零。在维数 1/8 处，首零的上下界仍相差一个对数平方根因子。

[Dub](https://arxiv.org/pdf/1112.4399) · [New](https://doi.org/10.1007/BF01608542) · [BCSpair](https://arxiv.org/pdf/2609.25348v1) · [CJNErr](https://arxiv.org/pdf/2611.09151v1) · [JKNmod](https://arxiv.org/abs/0807.4739)

## D31

[The cost of random pinning near criticality](output/pdf/pinning-en.pdf) · [随机钉扎的压强与磁化损失](output/pdf/pinning-zh.pdf) · [TeX](papers/pinning/main.tex)

The earlier Bernoulli calculation at criticality is in archived paper 09. On square tori we let the field vanish and the size grow together in a bounded thermal window. For independent nonnegative pins with a common mean, the leading losses in quenched pressure and mean magnetization depend on the spatially averaged variance. This includes hard pins and one random site. The hypotheses exclude a general signed or correlated random field.

旧版 09 已有临界点的 Bernoulli 计算。这里在有界热标度窗口内，同时令外场趋零、方格环面增大。对独立、非负且均值相同的钉扎，淬火压强和平均磁化损失的首项由空间平均方差决定，包括硬钉扎和只有一个随机点的情形。一般变号或相关随机场超出范围。

[Old](https://github.com/certainpineapple/Ising-in-a-field/blob/c03c196590d1fe884257690859237d558f2b5201/output/pdf/sampling-en.pdf) · [OldC](https://github.com/certainpineapple/Ising-in-a-field/blob/c03c196590d1fe884257690859237d558f2b5201/output/pdf/crossover-en.pdf) · [CJN](https://arxiv.org/abs/1709.00582v2) · [CSZ](https://arxiv.org/abs/1312.3357v3) · [FZ](https://arxiv.org/abs/hep-th/0112167) · [Ch](https://arxiv.org/abs/1404.7178v2)

## E20

[Exact ranks of reflected spin windows](output/pdf/grid-en.pdf) · [镜像窗口的精确秩](output/pdf/grid-zh.pdf) · [TeX](papers/grid/main.tex)

E20 uses boundary Pfaffians and nonintersecting paths to determine reflection ranks for specified windows with free boundaries, zero field and reflection symmetry. The volume-uniform lower bounds use the stated clearance conditions and fixed positive lower and finite upper bounds on every coupling.

利用同面 Pfaffian 和不交路径，确定自由边界、零场和反射对称条件下指定窗口的镜像矩阵秩。对外盒大小一致的定量下界还要求满足文中的留边条件，且所有耦合都有统一的正下界和有限上界。

[GBK](https://www.lorentz.leidenuniv.nl/IL-publications/dissertations/sources/Boel_1978.pdf#page=21) · [Lis](https://arxiv.org/abs/1606.06068) · [Xia](https://arxiv.org/abs/1511.01230) · [Chen](https://arxiv.org/abs/1511.00778)

## E21

[Spin combinations near a free boundary](output/pdf/layer-spectrum-en.pdf) · [自由边界附近的层组合](output/pdf/layer-spectrum-zh.pdf) · [TeX](papers/layer-spectrum/main.tex)

Building on Bariev’s boundary correlations and work on Hankel spectra, E21 studies powers and amplitudes after cancellation between layers. The number of layers and the real coefficients stay fixed. For the [four-layer corollary](papers/layer-spectrum/four.tex) the same combination is used at both ends in the critical zero-field half-plane with a free boundary. The attainable exponents are 1, 5 and 9. The proof uses the lattice form factors derived in E21. It does not classify different combinations at the two ends or the attainable exponents for five or more layers.

从 Bariev 的边界关联和已有 Hankel 谱理论出发，研究层间抵消后的衰减幂和振幅。层数与实系数都须固定。[四层推论](papers/layer-spectrum/four.tex)考虑临界零场、自由边界的半平面，两端使用同一组层系数。由 E21 推导的晶格形状因子可得，可达指数恰为 1、5、9。该推论未对两端系数不同的互关联或五层以上的可达指数作分类。

[Bar](https://www.mathnet.ru/eng/tmf2370) · [Wu](https://doi.org/10.1103/PhysRev.149.380) · [CHM](https://arxiv.org/abs/1904.09168v4) · [Fedele](https://arxiv.org/abs/1903.11572)

## E22

[Approximating a critical correlation by chains](output/pdf/power-rank-en.pdf) · [逼近临界关联需要多少条链？](output/pdf/power-rank-zh.pdf) · [TeX](papers/power-rank/main.tex)

Wu’s diagonal product, Zolotarev theory and exponential sums provide starting points. Braess and Hackbusch give an upper bound on a continuous interval. For the integer window A ≤ i,j ≤ M let T = log(M/max(A,q)). When T and q/T both diverge, the negative log of the best entrywise relative error is asymptotic to π²q/T for both real rank q and positive exponential mixtures, for the two stated target kernels. The application to a planar separator gives a lower bound on error.

起点包括 Wu 的对角线乘积、Zolotarev 理论和指数和逼近。Braess 与 Hackbusch 已给出连续区间上的上界。对整数窗口 A ≤ i,j ≤ M，令 T = log(M/max(A,q))。当 T 与 q/T 都趋于无穷时，文中两类目标核在实秩 q 和正指数混合下的最佳逐项相对误差，其负对数都渐近于 π²q/T。对平面孔边分隔的应用只给出误差下界。

[Wu](https://doi.org/10.1103/PhysRev.149.380) · [CHM](https://arxiv.org/abs/1904.09168v4) · [Mou](https://arxiv.org/abs/1909.06911) · [BT](https://arxiv.org/abs/1609.09494) · [BM](https://doi.org/10.1016/j.acha.2009.08.011) · [McL](https://arxiv.org/abs/1606.00123) · [Koy](https://arxiv.org/abs/2301.08931) · [BH](https://doi.org/10.1007/s00211-025-01523-1)

## E23

[Two-matrix error at criticality](output/pdf/critical-matrix-en.pdf) · [临界压强的双矩阵误差](output/pdf/critical-matrix-zh.pdf) · [TeX](papers/critical-matrix/main.tex)

E23 gives two power bounds for a particular ratio of operator norms in the critical variational problem. Their exponents differ. The estimates leave the predicted finite-entanglement exponent open. For a cyclic cut, a binary matrix records the fermionic signs and gives a Schmidt rank bound for every choice of starting site.

对临界变分问题中特定的算子范数商给出两侧幂律界。两端指数仍有差距，有限纠缠标度预言的指数尚未确定。对环上的分割，用二元矩阵记录费米重排符号，给出适用于任意排序起点的 Schmidt 秩界。

[base](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/matrices) · [poll](https://arxiv.org/abs/0812.2903) · [tnr](https://arxiv.org/abs/1412.0732) · [cv](https://arxiv.org/abs/0907.3184) · [fc](https://arxiv.org/abs/1003.1110) · [fedele](https://arxiv.org/abs/1903.11572)

## E24

[Boundary runs and renewal equations](output/pdf/renewal-en.pdf) · [边界连续段与更新方程](output/pdf/renewal-zh.pdf) · [TeX](papers/renewal/main.tex)

E24 starts from the pressure representation of Gamarnik and Katz. It estimates the endpoint atom and the pressure error from finite boundary runs. The input is a set of exact half-plane probabilities whose computation has its own cost.

从 Gamarnik 和 Katz 的压强表示出发，估计端点原子和有限连续段带来的压强误差。输入为精确半平面段概率，计算这些概率本身另有成本。

[GK](https://arxiv.org/abs/0807.1551) · [corners](https://github.com/certainpineapple/Ising-in-a-field/tree/c03c196590d1fe884257690859237d558f2b5201/paper/corners) · [Ott](https://arxiv.org/abs/1810.06869) · [Kaluza](https://www.columbia.edu/~wt2319/Renewalseq.pdf) · [Leb](https://cmsr.rutgers.edu/images/people/lebowitz_joel/publications-archived/jll.pub_101.pdf)

## E32

[Spectra of the critical square and its centre line](output/pdf/bulk-spectrum-en.pdf) · [临界方格的体内谱与中心截线谱](output/pdf/bulk-spectrum-zh.pdf) · [TeX](papers/bulk-spectrum/main.tex)

Laptev obtained the leading planar line law and studied the local operators for a flat interface. His weighted formula also gives the leading power-kernel count after a Fourier comparison. After taking a trace-norm limit we compare a free square with the corresponding part of the plane. We calculate the signed tails of the difference for half-square and centre-line observations. These statements concern spectra of limiting operators. They give no uniform error for simultaneous growth of lattice size and index.

Laptev 已给出平面截线的首项，并研究了平直界面的局部模型。加权公式结合 Fourier 比较也能给出文中纯幂核的计数首项。取迹范数极限后，这里比较自由方格与平面相同窗口，分别求半方格和中心截线上差算子的正负谱尾。结论针对极限算子，未给出格长与序号同时增长时的一致误差。

[L74](https://doi.org/10.1007/BF01149794) · [L77](https://www.mathnet.ru/eng/dan41254) · [L81](https://www.mathnet.ru/eng/mmo411) · [CHI](https://arxiv.org/abs/1202.2838v3) · [CHI2](https://arxiv.org/abs/2103.10263v2) · [Grid](https://github.com/certainpineapple/Ising-in-a-field/tree/45f736de7b42e15240a37036c8fe16dc5c562d6e/papers/grid) · [Layers](https://github.com/certainpineapple/Ising-in-a-field/tree/45f736de7b42e15240a37036c8fe16dc5c562d6e/papers/layer-spectrum) · [Chains](https://github.com/certainpineapple/Ising-in-a-field/tree/45f736de7b42e15240a37036c8fe16dc5c562d6e/papers/power-rank)

## E33

[Row ranks on long Ising strips](output/pdf/strip-rank-en.pdf) · [自由长条带的单行秩与联合秩](output/pdf/strip-rank-zh.pdf) · [TeX](papers/strip-rank/main.tex)

Kaufman’s spinors and Hucht’s analysis of the free rectangle supply the transfer-matrix background. Fixed Majorana degree already bounds an operator orbit in quantum chains. At fixed strip width we give exact ranks for selected rows once the strip is sufficiently long. The separation test allows finitely many exceptions along each curve. At width two there is resonance with no rank loss. Integer certificates cover widths 2 through 18 at the isotropic critical point. Exact rank does not control numerical conditioning.

以 Kaufman 的旋量方法和 Hucht 的自由矩形分析为背景。条带宽度固定且长度充分大时，给出选定若干行的精确秩。已有量子链研究用固定 Majorana 次数约束算子轨道。分离条件在每条指定曲线上允许有限个例外。宽二时确有共振而秩不降。各向同性临界点另有宽度 2 到 18 的整数证书。实数域上的秩不能保证数值稳定性。

[Kaufman](https://doi.org/10.1103/PhysRev.76.1232) · [Hucht](https://arxiv.org/abs/1609.01963) · [Hucht3](https://arxiv.org/abs/2103.10776) · [Bug](https://arxiv.org/abs/0708.3643) · [Ior](https://arxiv.org/abs/1011.2603) · [Dutta](https://arxiv.org/abs/2004.07981) · [MPV](https://doi.org/10.1007/JHEP03%282025%29062)
