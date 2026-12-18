# The square-lattice Ising model in a field

**Research manuscripts in preparation · 中英文研究稿整理中**

The project studies pressure, magnetization and response functions of the nearest-neighbor
ferromagnet on the square lattice. The main question is how to recover infinite-volume
quantities at nonzero uniform field from local data with a controlled error. Related arguments
study positive representations, transfer spectra, critical scaling and restrictions on analytic
forms of the solution.

The [source concordance](RECORDS.md) tracks 299 original research records. Each completed entry
will point to the actual hypotheses and proof, including the precise scope of any finite
certificate. The collection contains propositions, partial arguments, calculations and
obstructions. The project does not claim a closed-form solution of the general field problem.

## How to review the work

- [English manuscript](output/pdf/paper-en.pdf) and [中文论文](output/pdf/paper-zh.pdf) share a
  [TeX source](paper/manuscript.tex) and use the same theorem and equation numbers.
- [Boundary equation](paper/sections/boundary.tex) proves existence, uniqueness and a stopping
  rule. [Inversion](paper/sections/inversion.tex) gives a real equation of state with a
  summable tail through the zero-field endpoint.
- [Geometric convergence at high temperature](paper/sections/weak.tex) gives
  a zero-field susceptibility series. The [interval algorithm](paper/appendices/weak.tex)
  yields [four field calculations](output/checks/inverse.json) including a weak-field
  magnetization and a zero-field susceptibility.
- [Critical coefficients](paper/sections/critical.tex) have individual asymptotics
  and eventual difference signs. The proof uses a known magnetization theorem
  on the real axis. The threshold for each sign is unspecified.
- [Critical algebraic approximations](paper/sections/completion.tex) converge
  in relative error uniformly over positive fields for each fixed set
  of exponents. The [finite sign calculation](paper/appendices/critical.tex)
  proves uniqueness for [four degree-46 completions](output/checks/critical.json).
  Their limiting amplitudes belong to the individual approximations.
- [Noncritical uniform bounds](paper/sections/phases.tex) use a free square
  for the high-temperature susceptibility and the spontaneous magnetization
  at low temperature. [Ten estimates](output/checks/phases.json) cover every
  nonzero real field at their respective fixed temperatures.
- [Matching polynomials and the first imaginary-field zero](paper/sections/matching.tex)
  give a graph-size independent remainder at weak coupling and a square-lattice
  limit. The [small-graph appendix](paper/appendices/matching.tex) explains the
  [five exact comparisons](output/checks/matching.json).
- [Moments of the zero distribution](paper/sections/moments.tex) recover two columns of
  the inverse polynomials from returns on a path tree and deletion of a three-leaf star.
  [Finite path memory](paper/sections/memory.tex) gives a convergent norm bound at the
  matching limit and seven zero-free sectors. The [arithmetic appendix](paper/appendices/walks.tex)
  explains the [signed determinant and path bounds](output/checks/walks.json).
- [Two rational bounds](paper/sections/quadrature.tex) use one list of moments for
  all positive fields. The [integration appendix](paper/appendices/quadrature.tex)
  derives the rounding errors and reports [seven uniform widths](output/checks/spectrum.json).
- [Low-temperature contours](paper/sections/contours.tex) give a bound on every
  strong-field coefficient up to the activity circle for q below 2/7.
  [Response estimates](paper/sections/cold_response.tex) cover the positive field
  axis and its right endpoint at zero. The [counting appendix](paper/appendices/contours.tex)
  derives [four weighted tails](output/checks/contours.json) independently of the initial coefficients.
- [Four diagonal strips](paper/sections/strips.tex) recover pressure coefficients.
  [Positive mixtures of chains](paper/sections/chains.tex) represent the pressure
  and magnetization for $0<q=e^{-2K}\le 1/4$, with a continuous density bounded
  below and a known atom. [Two tests](paper/sections/chain_exclusion.tex)
  exclude a common probability in this kernel for $0.56054\le q<1$.
  See the [integer and interval checks](output/checks/chains.json) and the
  [precedent in Jha, Section V](https://arxiv.org/pdf/2504.18744v2#page=6).
- A [degree-48 approximation](paper/sections/anchor.tex) fits two zero-field
  quantities and 46 strong-field coefficients with uniform error control.
- [Coefficient inequalities on finite graphs](paper/sections/replicas.tex)
  yield a [majority representation](paper/sections/majority.tex) at every
  temperature. This gives a different family of kernels from the chain integral.
  The [interval calculator](scripts/majority.py) uses the known prefix of the
  probability distribution and bounds its remaining mass.
- [Zero-field covariance bounds](paper/sections/clustering.tex) control the
  [complex perturbations of independent site fields](paper/sections/pinning.tex)
  away from criticality. For a [square with plus boundary](paper/sections/surface.tex)
  in the ordered phase, the closest zeros on the inverse-side-length scale
  approach a surface-energy constant on the negative real axis.
- [Noncritical fields](paper/sections/field_filter.tex) admit a polynomial
  filter with root-exponential error. The [large-moment estimates](paper/sections/moment_limits.tex)
  also give a [critical construction](paper/sections/critical_field.tex) that converges
  in relative error over all positive fields. Its [order-46 sign tests](output/checks/field_series.json)
  certify the shape of the approximants. Their error at that order is unknown.
- The [Bernstein coefficients](paper/sections/bernstein.tex) give a
  temperature-independent [integer table](data/bernstein46.json) of sampling weights.
  [Deletion ratios](paper/sections/pressure_correlation.tex) bound correlations in
  each lattice direction. A [double-cover argument](paper/sections/covers.tex)
  bounds the infinite-volume pressure and magnetization from
  [one square torus](paper/sections/torus.tex). The
  [two examples](output/checks/response_laws.json) compare these bounds with
  the table at order 46.
- [Local recursion](paper/sections/growth.tex) generates the site and bond
  series from lattice adjacency. The related [integral equation](paper/sections/evolution.tex)
  starts at saturation and has countably many marked graphs. A
  [random-bond comparison](paper/sections/random_edges.tex) treats
  independent dilution. The [local calculation](output/checks/local_growth.json)
  includes a reconstruction of the first 91 entries of the sampling table.
- The [temperature estimates](paper/sections/thermal.tex) give a uniform
  modulus and [sharp powers for two specific truncation errors](paper/sections/critical_table.tex).
  A separate [component expansion](paper/sections/components.tex) controls
  omitted large connected sets. See [conditional claims and corrections](DEPENDENCIES.md)
  for the precise dependencies of the stronger critical statements.
- [Physical response denominators](paper/sections/spin_physical.tex) give the
  exact susceptibility pole orders away from the two real roots. A separate
  [integer calculation](paper/appendices/spin.tex) recovers [26 rational functions](data/spin12.json).
  [Field coefficients](paper/sections/spin_filter.tex) further bound the dimension
  of the low-temperature interpolation problem.
- [Independent complex fields](paper/sections/field_blocks.tex) treats
  signed real backgrounds near the critical coupling. The
  [single branch face](paper/sections/cone_gap.tex) argument gives
  a strip uniform in the number of sheets at fixed high temperature.
  This yields [cut spectrum estimates through zero field](paper/sections/cone_spectrum.tex).
- A [two-direction sweep](paper/sections/thermal_sweep.tex) computes
  low- and high-temperature coefficients at a fixed field parameter.
  [Direct contractions](scripts/thermal_sweep.py) check the two stored
  tables by different changes of variables.
- [Strip bounds and weighted codes](paper/sections/strip_gap.tex)
  express the pressure gap as a combination of three cut entropies.
  Two adjacent widths give lower and upper bounds. The
  [integer calculation](scripts/strip_bounds.py) also bounds magnetization.
- One [temperature curve](paper/sections/temperature_curve.tex) relates the cold and hot
  expansions to a field expansion. [Schur interpolation](paper/sections/thermal_schur.tex)
  gives pressure and magnetization intervals from both ends, including optional
  zero-field information. [Unequal orders](paper/sections/paired_thermal.tex) give
  a bound on the physical cut spectra. The [numerical appendix](paper/appendices/temperatures.tex)
  compares the enclosures with adjacent strips.
- [Four boundary masses](paper/sections/four_anchors.tex) use two zero-field
  values and the pressure at an imaginary field. The [uniform error proof](paper/sections/uniform_field.tex)
  controls the full interval widths even if both field and temperature
  vary with the truncation order.
- [Constraints shared across fields](paper/sections/shared_measure.tex) give
  intervals at K = 0.44 and h = 0.01. [Four measures](paper/sections/moment_witness.tex)
  prove a lower bound on the width required by one specified set of
  fixed-temperature data. The [input tables and witnesses](data/field_constraints),
  [arithmetic proof](paper/appendices/field_data.tex) and
  [comparison report](output/checks/field_constraints.json) make the distinction
  between these two statements explicit.
- The [low-temperature moment argument](paper/sections/ordered_moments.tex)
  treats arbitrary orders for q at most 2/7. It gives sharp orders of the
  two widths for a specified measure class, even with finitely many extra
  field derivatives at fixed auxiliary points.
- [Homogeneous scores on exterior powers](paper/sections/scored_exterior.tex)
  force a sum of pressure differences over successive temperature doublings
  to have a prescribed value. At equal coupling and field the Ising curve
  fails this test. The [two certificates](output/checks/dyadic.json) treat
  spin weights and high-temperature edge weights separately.
- [After summing one sublattice](paper/sections/decimation.tex), the
  curvature of a basis maximum bounds how well fixed positions can fit
  the pressure near criticality. With variable positions the
  [score of a single column](paper/sections/pressure_probe.tex)
  recovers a finite partition function. The same calculation quantifies
  the small signal even under the best independent block proposal.
- [Duplicating a binary column](paper/sections/local_codes.tex) expresses
  a local minus probability as a ratio of two spectral differences.
  The denominator is at least 21/64. The [worked examples](paper/appendices/local_codes.tex)
  distinguish enumeration on a small graph from the row sums used
  for [larger square regions](output/checks/local_code.json).
- [Four spins on one face](paper/sections/four_spin.tex) give a positive
  error when the zero-field Pfaffian rule is used in a positive field.
  The [single-bond response](paper/sections/bond_response.tex) bounds a
  logarithmic field derivative using six neighboring spins. Two
  [improvements to the Bethe bound](paper/sections/branched.tex)
  have separate proofs and [finite checks](paper/appendices/four_spin.tex).
- A [transverse covariance sum](paper/sections/transverse.tex) bounds the
  change in inverse correlation length. Keeping the endpoints of a path
  inside the box gives a [whole-boundary estimate](paper/sections/screening.tex).
  This controls [zero-field moment reconstruction](paper/sections/tilted_moments.tex)
  at fixed field and on the critical scale. Separate row and disk estimates
  give [bounds for the critical magnetization amplitude](paper/sections/amplitude_bounds.tex)
  with a [rational certificate](output/checks/screening.json).
- The [zero-field plane kernel](paper/sections/plane_kernel.tex) gives the
  coefficients of a field supported on a finite square. A [common sign on
  both orientations](paper/sections/sign_projection.tex) selects the
  required minors. For a uniform field the [cylinder comparison](paper/sections/cylinder_mass.tex)
  relates pressure and magnetization errors to the axial inverse
  correlation length. The [appendix](paper/appendices/plane_kernel.tex)
  explains what the numerical spin gap measures.
- [Random positive marks](paper/sections/dilution.tex) include both
  finite site fields and hard pins. The comparison quantifies the
  critical loss when each realization is normalized separately.
  For [independent sampling of field positions](paper/sections/sparse_angle.tex),
  the critical limit determines a common fluctuation of the two
  outputs and an optimal squared cosine at a sparse budget.
  The [finite checks](paper/appendices/thinning.tex) distinguish the
  torus average from local fields on the plane.
- [Shared field signs](paper/sections/shared_sign_codes.tex) give one
  threshold for the pressure and another for the relative variance.
  The [neutral gas](paper/sections/plasma.tex) determines the weak
  coupling limit of two critical layers. [Pair constraints](paper/sections/block_projection.tex)
  strictly improve the resulting magnetic amplitude inequality.
  The [calculation](paper/appendices/sign_codes.tex) separates the
  conditional plasma estimate from rational lattice bounds.
- [Real rotations on the edges](paper/sections/rotation_filter.tex)
  give a determinant average. Its sign coefficients count closed
  histories with positive weights. [Successive sign averages](paper/sections/rotation_pressure.tex)
  express pressure and magnetization through an integral and corrections
  at growing length scales. The [finite calculation](paper/appendices/rotations.tex)
  includes an exact comparison of three ways to compute the determinant
  coefficients and pressure intervals with rational endpoints.
- [Independent rows](paper/sections/polar_chains.tex) yield a convergent
  series and the first winding coefficient on a cylinder. A
  [two-dimensional determinant](paper/sections/polar_rotations.tex)
  gives a second expansion about a different starting point. Both
  require more data at higher orders. See the [exact finite checks
  and numerical comparisons](paper/appendices/midpoint.tex).
- [Staggered eight-site blocks](paper/sections/brick_pressure.tex) give
  three expansions with explicit tails. [Adaptive cuts](paper/sections/sparse_sectors.tex)
  evaluate all coefficients through degree $n$ in $2^{O(\sqrt n)}$
  arithmetic operations. The [three-color bound](paper/sections/color_tensors.tex)
  concerns representations of the full array of local responses.
  [Checks](paper/appendices/bricks.tex) include two plane intervals for
  each observable and the finite coefficients in [integer form](output/checks/bricks.json).
- A [two-corner rotation](paper/sections/junction_rotation.tex) leads to
  a stationary transition. Using [whole rows](paper/sections/markov_rows.tex)
  gives a finite column recurrence. Using [rows and columns](paper/sections/contour_rows.tex)
  transforms low-temperature coefficients into a convergent series at
  nonzero field. [Directional estimates](paper/sections/directional_mass.tex)
  bound the plane covariance decay rate from below and bound the two
  cylinder errors from above. See the [worked examples](paper/appendices/markov_rows.tex)
  and [run counts and intervals](output/checks/markov.json).
- The [low-temperature cut](paper/sections/wall_corner.tex) and the
  [high-temperature cut](paper/sections/bond_corner.tex) give the
  first nonzero coefficient of each exterior power of a finite corner.
  The [complex temperature disk](paper/sections/wall_analytic.tex)
  gives a uniform real-field error bound including the one-sided
  derivatives at zero for the low-temperature pressure series.
- [Finite constraints on the chain measure](paper/sections/zero_data.tex)
  allow distinct pressures. The [Borel integral](paper/sections/zero_borel.tex)
  recovers magnetization from all one-sided derivatives under a proved
  low-temperature decay bound. [Planar boxes](paper/sections/zero_box.tex)
  supply the derivatives deep in the ordered phase.
- [One selected coupling](paper/sections/zero_single.tex) suffices to recover
  each integer activity polynomial using finitely many responses per order.
  If the coupling can vary with the target order, the alternatives use
  [a quadratic number of responses](paper/sections/zero_moments.tex)
  or [one high derivative](paper/sections/zero_one.tex). The input
  precision and generation cost grow with the order.
- [Two Laurent coefficients](paper/sections/polar_second.tex) for the full
  loop field and [transfer inversion](paper/sections/polar_rebuild.tex)
  reduce the extra data needed to reconstruct the directional rows.
  [Large-area coefficients](paper/sections/polar_area.tex) supply 38 of 317
  inputs through order twelve. The [finite comparison](paper/appendices/polar.tex)
  uses both an open rectangle and eigenvalue interpolation.
- [All response orders](paper/sections/resonance_response.tex) and the
  [single-vacancy correction](paper/sections/resonance_gap.tex) give pole
  coefficients tested against [55 exact fractions](data/responses10.json).
  The [joint independence theorem](paper/sections/resonance_independence.tex)
  treats all response orders and several field substitutions. Its
  real-variable conclusion for magnetization requires two independently
  varying couplings and a varying positive field.
- [Locations and multiplicities](paper/sections/resonance_profile.tex)
  identify every term at minimal bond degree. A [local spin determinant](paper/sections/resonance_segment.tex)
  and [factorization at a single bond crossing](paper/sections/resonance_factor.tex)
  give all signed leading amplitudes. [Checks with individual weights](paper/appendices/resonance.tex)
  cover endpoint and full-strip calculations.
- [Fourth field derivative](paper/sections/spin_even.tex) treats both families
  of even roots of unity. The proof of [joint independence](paper/sections/spin_independence.tex)
  uses independent couplings on the two lattice axes. It does not cover the isotropic diagonal.
- [Commutator lengths](paper/sections/spin_cost.tex) bound the number of
  vertical bonds at each field degree. They yield [pole estimates](paper/sections/spin_selection.tex)
  and an [explicit susceptibility coefficient](paper/sections/spin_odd.tex).
  A [finite-field table](data/loop12mod.json) tests the estimates through order twelve.
- [Mixed derivatives at equal couplings](paper/sections/mixed_derivatives.tex)
  use a growing band of low-temperature coefficients. The line restrictions
  apply when the fixed exponential parameter is transcendental. They leave
  the critical-temperature specialization undecided.
- [Numerator constraints](paper/sections/numerator_freedom.tex) quantify
  what remains undetermined by specified leading terms. The
  [loop sweep](paper/sections/loop_sweep.tex) uses finite rectangles
  with a quadratic length bound in the expansion order.
- [Moving the field into the vertex weights](paper/sections/loop_variables.tex)
  leads to [cyclotomic denominators](paper/sections/loop_poles.tex) and an
  [auxiliary particle return](paper/sections/loop_xxz.tex).
  The [positive-field continuation](paper/sections/loop_lens.tex) and
  [direct disk](paper/sections/loop_disk.tex) give pressure and magnetization
  bounds. [Ninth-order examples](output/checks/loop.json) include a point at
  which the bounds are too wide to be useful.
- [The shortest recurrence in a run count](paper/sections/axis_recurrence.tex)
  gives [integer data](data/axis8.json) and [isotropic polynomials](data/axis17.json).
  [Finite-length cancellation](paper/sections/axis_sweep.tex) gives a second
  algorithm with a bound on matrix sizes. See the
  [independent box calculation](paper/appendices/axis_recurrence.tex).
- [Exact directional denominators](paper/sections/axis_poles.tex) follow from
  [a finite particle calculation](paper/sections/axis_walk.tex) and
  [two vacuum resonances](paper/sections/axis_exception.tex). The
  [arithmetic appendix](paper/appendices/axis.tex) gives a second check of 164 leading terms.
- [The closest poles](paper/sections/rod_poles.tex) constrain [mixed differential relations](paper/sections/rod_independence.tex)
  when the couplings vary independently. They also give [high-area pressure coefficients](paper/sections/high_area.tex),
  a [diagonal correction](paper/sections/area_diagonal.tex) and a [positive band of inverse coefficients](paper/sections/inverse_band.tex).
  The [second derivation](paper/appendices/high_area.tex) includes a direct shape count.
- [Independent couplings](paper/sections/directional.tex) resolve the inverse series by direction.
  [Two finite strips](paper/sections/rods.tex) suffice at each transverse order. See the
  [zero-free region](paper/sections/complex_bonds.tex), [inverse equation](paper/sections/rod_resum.tex)
  and [finite calculations](paper/appendices/directional.tex).
- [Zero-field constraints](paper/sections/envelopes.tex) give sharp pressure bounds in a
  larger class of majority laws. The [critical width](paper/sections/critical_width.tex)
  is compared to a [pressure polynomial](paper/sections/folding.tex) using zero angles.
  The [joint region](paper/sections/joint.tex) treats two responses with a shared spectrum.
  See the [interval evaluator](scripts/eval_local.py) and [comparisons](output/checks/field_bounds.json).
- [Corner minors](paper/sections/cuts.tex) lead to a [rectangle algorithm](paper/sections/sweep.tex)
  over truncated series. [Spectral bounds](paper/sections/cones.tex) cover fixed nonzero real
  fields and distinguish the cost of representing a boundary from a scalar error estimate.
- [Row transfer](paper/sections/rows.tex) bounds every cut of a matrix power or a strip
  eigenvector. The [certificate appendix](paper/appendices/transfer.tex) explains how to
  verify the [seven pressure and magnetization intervals](output/checks/transfer.json).
- The [two-matrix formula](paper/sections/local.tex) expresses the growth rate as a limit
  of finite variational problems. [Strict growth](paper/sections/strict.tex) rules out finite
  termination of this particular hierarchy. The [single-field estimate](paper/sections/response.tex)
  produces [magnetization enclosures](output/checks/local.json) from quadratic trials.
- The [optimal pressure error](paper/sections/gap.tex) has upper and lower bounds
  exponential in the negative square of the logarithm of the dimension.
  [Constructive trials](paper/sections/construct.tex) and a
  [rational algorithm](paper/sections/rational.tex) give direct approximations with
  separate real operation and bit cost estimates.
- [One-site contractions](paper/sections/scattering.tex) define a
  [return operator](paper/sections/returns.tex) without using a thermodynamic value
  as input. The [covariance expansion](paper/sections/covariance.tex) bounds the sum
  outside a ball. [Two coefficient calculations](paper/appendices/returns.tex)
  give the [return moments](output/checks/returns.json).
- [Shifting a strip cut](paper/sections/shift.tex) relates the
  [optimal pressure error to the actual corner tail](paper/sections/equivalence.tex).
  The [first missed coefficient](paper/sections/first.tex) includes every tied
  direction left out of the truncation. [Local matrix updates](paper/sections/series.tex)
  recover pressure coefficients with [rational and modular checks](output/checks/series.json).
- [Columns of matrix products](paper/sections/words.tex) give a second coefficient
  algorithm that is valid in finite fields. The [47 rational moments at q = 1/2](data/corner_words47.json)
  determine [joint bounds](paper/sections/values.tex) for pressure and spin at
  [two real activities](output/checks/moments.json).
- [Temperature polynomial reconstruction](paper/sections/regenerate.tex)
  starts from local operators. The [modular samples](data/word46.json)
  recover all 46 rows of the [inverse](data/inverse46.json) and
  [pressure](data/pressure46.json) tables. The rectangle method
  recomputes the first 13 rows on a separate grid.
- The [normalized half-row equations](paper/sections/half.tex) have a solution
  unique up to basis and sign. A [cubic system](paper/sections/cubic.tex) gives
  pressure and magnetization by fourth-power traces. The classification uses a
  dense range condition. Dropping it admits a branch with strictly lower pressure.
- A [scalar equation on binary words](paper/sections/angular.tex) determines
  every pressure coefficient. Its [first pole and two word kernels](paper/sections/kernels.tex)
  recover the growth rate and the irreducible triple. The
  [coefficient code](scripts/corner_scalar.py) needs no spectral input.
- [Runs of plus spins](paper/sections/runs.tex) give a scalar renewal equation
  with a positive root strictly inside its disk of convergence. A finite strip
  proof is included. The [arithmetic appendix](paper/appendices/runs.tex)
  explains the [24 probability ratios](data/corner_boundary23.json) and
  [two ways to bound the pressure](output/checks/boundary.json).
- [Bulk and boundary correlations](paper/sections/bulk.tex) identify the
  common exponential rate and prove summability of the boundary covariance
  at that rate. A [shift of the run moments](paper/sections/radius.tex)
  gives the exact convergence radius and the ratio of successive pressure
  errors. The unshifted series has a separate criterion.
- [Exact boundary moments](paper/sections/filter.tex) give finite pressure
  bounds. A matching worst-case lower bound is for a larger measure class.
  The [degree comparisons](output/checks/filters.json) distinguish conditional
  precision from verification on a synthetic measure.
- [Source concordance](RECORDS.md) tracks the arguments in the manuscript. The
  [dependency list](DEPENDENCIES.md) identifies conditional inputs and corrections.
- [Verification scope](VERIFICATION.md) identifies exactly what the computational checks establish.
- [Sources and methods](CITATIONS.md) records references and their role.
- [AI contributions](AI_CONTRIBUTIONS.md) describes human direction and AI assistance.

## 二维有场 Ising 模型

[中文论文](output/pdf/paper-zh.pdf)与[英文论文](output/pdf/paper-en.pdf)共用一套 TeX 源文件。当前正文给出台阶边界的解析选解、逐阶停止规则，以及以压强反演求实场状态方程的证明。计算附录区分直接枚举、有限阶递推和两份数据表之间的恒等式核验。

本项目研究正方晶格最近邻铁磁模型的压强、磁化与响应函数。中心问题是怎样从局部数据出发，在一般非零均匀外场下求得具有误差控制的热力学量。[角子式的消失阶](paper/sections/cuts.tex)给出[矩形双向压缩算法](paper/sections/sweep.tex)的维数界。[实场下的角谱](paper/sections/cones.tex)一节给出上下界及中心磁化的误差。

[高温反演级数](paper/sections/weak.tex)在零场端点以几何速度收敛，给出磁化率的温度展开。[区间算法](paper/appendices/weak.tex)附[四组复算数据](output/checks/inverse.json)，包括弱场磁化及零场磁化率。

[临界系数](paper/sections/critical.tex)一节由已有的实轴磁化定理推导逐项渐近和各固定阶差分的最终符号。这里没有给出符号开始稳定的阶数。

[临界代数近似](paper/sections/completion.tex)对每组固定的指数给出正实场上的一致相对收敛。[有限阶符号检验](paper/appendices/critical.tex)证明[四种 46 阶近似](output/checks/critical.json)各有唯一正根。振幅区间分别对应四个近似方程。

[非临界一致界](paper/sections/phases.tex)在高温用自由方盒夹住磁化率，在低温用自发磁化确定端点。[十组误差上界](output/checks/phases.json)分别对指定温度下的全部非零实场成立。

[匹配多项式与首个虚场零点](paper/sections/matching.tex)一节给出弱耦合时与图大小无关的余项和正方晶格极限。[小图附录](paper/appendices/matching.tex)说明如何复核[五组精确比较](output/checks/matching.json)。

[零点分布的矩](paper/sections/moments.tex)一节从路径树上的闭游走与三叶星删除恢复反演多项式的前两列。[有限路径记忆](paper/sections/memory.tex)给出匹配极限下收敛的范数界及七组无零扇形。[算术附录](paper/appendices/walks.tex)说明如何核验[主子式符号和路径界](output/checks/walks.json)。

[两套有理求积规则](paper/sections/quadrature.tex)把同一组零点矩用于全部正场。[积分附录](paper/appendices/quadrature.tex)推导舍入误差并列出[七组全场相对宽度](output/checks/spectrum.json)。

[低温轮廓](paper/sections/contours.tex)给出 q 小于 2/7 时直到活度圆周的系数界。[响应估计](paper/sections/cold_response.tex)覆盖正场与零场右极限。[整数计数附录](paper/appendices/contours.tex)由轮廓推出[四组加权余项](output/checks/contours.json)，这一步无需前 46 阶压强表。

[四条斜条带](paper/sections/strips.tex)可重建压强系数。在 $0<q=e^{-2K}\le 1/4$ 时，[正权链积分](paper/sections/chains.tex)同时表示压强与磁化，并给出连续密度的下界及原子质量。在 $0.56054\le q<1$ 时，[两项检验](paper/sections/chain_exclusion.tex)排除了这个核上对全部正场共用的概率测度。可查阅[计算证书](output/checks/chains.json)及 [Jha 第 V 节](https://arxiv.org/pdf/2504.18744v2#page=6)中的先例。

[48 次近似](paper/sections/anchor.tex)同时匹配两个零场量和前 46 个强场系数，并控制全场相对误差。[有限图逐项不等式](paper/sections/replicas.tex)给出所有温度下的[多数规则表示](paper/sections/majority.tex)。它与链积分使用不同的核。[区间程序](scripts/majority.py)使用已知的前若干项概率并控制剩余质量。

[零场协方差界](paper/sections/clustering.tex)控制非临界温度下的[独立格点复场扰动](paper/sections/pinning.tex)。对有序相的[全正边界方盒](paper/sections/surface.tex)，最近复场零点乘以盒长后趋向负实轴上的表面能常数。

[非临界场的多项式滤波](paper/sections/field_filter.tex)给出按阶数平方根指数衰减的误差界。[大阶矩估计](paper/sections/moment_limits.tex)还给出[临界构造](paper/sections/critical_field.tex)，证明在整个正场范围相对误差一致趋于零。[46 阶证书](output/checks/field_series.json)核验了三条近似曲线的形状，这一阶与真值的误差仍未知。

[伯恩斯坦系数](paper/sections/bernstein.tex)把温度与场的依赖分开，抽样权重可由[整数表](data/bernstein46.json)恢复。[删点比](paper/sections/pressure_correlation.tex)给出各方向的关联界。[二重覆盖](paper/sections/covers.tex)把[单个正方环面](paper/sections/torus.tex)的结果转为无限平面区间。[两组算例](output/checks/response_laws.json)可与 46 阶抽样表的区间直接对照。

[局部递推](paper/sections/growth.tex)只用格点邻接规则生成点与键的级数。[积分方程](paper/sections/evolution.tex)从饱和端出发，保留可数多个标记图。[随机键比较](paper/sections/random_edges.tex)处理独立稀释。[局部复算](output/checks/local_growth.json)包含抽样表前 91 项的独立重建。

[温度估计](paper/sections/thermal.tex)给出对外场一致的连续模，并可确定[两种指定截断的最坏误差幂次](paper/sections/critical_table.tex)。[分量展开](paper/sections/components.tex)另行控制遗漏大型连通集的误差。更强的临界结论所需的条件见[依赖与修订](DEPENDENCIES.md)。

[物理响应分母](paper/sections/spin_physical.tex)给出两个实根外的精确磁化率极点阶。[整数矩形计算](paper/appendices/spin.tex)恢复了 [26 个有理函数](data/spin12.json)。[逐场次约束](paper/sections/spin_filter.tex)进一步限制低温插值问题的维数。

[独立复场](paper/sections/field_blocks.tex)处理近临界区变号实背景下的无零带。[单分支面](paper/sections/cone_gap.tex)的证明在固定高温下对所有片数给出统一半宽，由此得到[直到零场的切割谱估计](paper/sections/cone_spectrum.tex)。

[温度系数的双向扫描](paper/sections/thermal_sweep.tex)在给定场参数处直接求两种展开。[矩形收缩程序](scripts/thermal_sweep.py)通过两种不同的变量代换核验已有数据。

[条带界与带权码](paper/sections/strip_gap.tex)将压强区间宽度表示成三个切割熵的组合。取相邻两种宽度即可得到上下界，[整数程序](scripts/strip_bounds.py)还可给出磁化区间。

[温度曲线](paper/sections/temperature_curve.tex)连结低温、高温及外场展开。
[Schur 插值](paper/sections/thermal_schur.tex)利用两端系数给出压强和磁化区间，可加入零场信息。
[两端不等阶插值](paper/sections/paired_thermal.tex)还给出了物理切割谱的上界。
[计算附录](paper/appendices/temperatures.tex)给出与相邻条带的比较。

[四个边界原子](paper/sections/four_anchors.tex)同时使用两个零场温度及纯虚场的可解值。
[一致截断界](paper/sections/uniform_field.tex)允许温度和外场随截断阶数一起变化。

[跨场约束](paper/sections/shared_measure.tex)给出 K = 0.44、h = 0.01 的压强与磁化区间。
[四份测度](paper/sections/moment_witness.tex)则证明，覆盖一组指定固定温度数据所容许的全部测度需要多宽的区间。
详见[输入与见证](data/field_constraints)、[算术证明](paper/appendices/field_data.tex)和[对照报告](output/checks/field_constraints.json)。

[低温矩的证明](paper/sections/ordered_moments.tex)处理 q 不超过 2/7 时的任意阶数。
即使额外给出固定辅助场处的有限阶导数，也可确定指定测度类中两种区间宽度的渐近阶。

[外幂上的齐次评分](paper/sections/scored_exterior.tex)要求一系列倍温差之和取指定值。耦合与场相等时，Ising 曲线不满足这个条件。[两份符号证书](output/checks/dyadic.json)分别检验自旋权重与高温展开的边权重。

[消去一个子格后](paper/sections/decimation.tex)，最优基期望的曲率限制了固定位置对临界点附近压强的拟合精度。允许位置随参数变动时，[单列评分](paper/sections/pressure_probe.tex)可以读出有限配分函数。文中也算出最优独立分块提议下的信号大小。

[复制二元码的一列](paper/sections/local_codes.tex)把局部负自旋概率写成两个谱差之比，分母至少为 21/64。[算例](paper/appendices/local_codes.tex)分别给出小图枚举和[较大方盒](output/checks/local_code.json)的逐行求和。

[同一面上的四点函数](paper/sections/four_spin.tex)给出把零场 Pfaffian 公式用于正场时的误差及其符号。[单键响应](paper/sections/bond_response.tex)利用六个邻点估计协方差的对数场导数。另有[两种 Bethe 压强下界改进](paper/sections/branched.tex)及[计算附录](paper/appendices/four_spin.tex)。

[横向协方差和](paper/sections/transverse.tex)控制逆关联长度的增量。保留有限路径的端点可得[整圈边界的磁化差估计](paper/sections/screening.tex)，用于控制固定场及临界尺度上[零场自旋矩重建](paper/sections/tilted_moments.tex)的误差。单行关联和与正边界圆盘另给出[临界磁化振幅界](paper/sections/amplitude_bounds.tex)及[有理数证书](output/checks/screening.json)。

[零场平面核](paper/sections/plane_kernel.tex)给出有限方盒内局部加场的展开系数，[两个方向共用一个符号](paper/sections/sign_projection.tex)选出所需子式。均匀有场时，[圆柱比较](paper/sections/cylinder_mass.tex)将压强、磁化误差与轴向逆关联长度联系起来。[计算附录](paper/appendices/plane_kernel.tex)说明了数值迭代可见的自旋谱隙。

[随机正场](paper/sections/dilution.tex)包括软场和硬钉正，临界比较给出逐个样本归一化后的损失首项。[独立抽样外场位置](paper/sections/sparse_angle.tex)给出临界尺度下两个输出的共同涨落及稀疏预算下的最优余弦平方。[有限核验](paper/appendices/thinning.tex)区分环面平均和全平面局部场。

[共享外场符号](paper/sections/shared_sign_codes.tex)给出压强和相对方差的两个阈值。[中性气体](paper/sections/plasma.tex)确定临界双层的弱耦合极限。[点对约束](paper/sections/block_projection.tex)严格改进由此得到的磁化振幅不等式。[计算附录](paper/appendices/sign_codes.tex)将依赖场论公式的估值与晶格有理界分列。

[格边上的实旋转](paper/sections/rotation_filter.tex)将配分函数写成行列式平均，符号展开的系数由闭合轨迹正权计数给出。[逐次平均符号](paper/sections/rotation_pressure.tex)将压强和磁化表示为积分和各个长度尺度上的修正。[复算附录](paper/appendices/rotations.tex)逐项核对了三种算法，并给出有理端点的压强区间。

[独立行展开](paper/sections/polar_chains.tex)给出收敛级数和圆柱的首个绕行系数。[二维行列式](paper/sections/polar_rotations.tex)从另一出发点给出第二种展开。两者都需要随阶数增长的数据。参见[有限精确核验及数值对照](paper/appendices/midpoint.tex)。

[错位八点分块](paper/sections/brick_pressure.tex)给出三种带显式余项的展开。[自适应切线](paper/sections/sparse_sectors.tex)以 $2^{O(\sqrt n)}$ 次算术运算求到第 $n$ 阶。[三色张量界](paper/sections/color_tensors.tex)研究保留全部局部响应时所需的标签代价。[核验附录](paper/appendices/bricks.tex)列出两组平面压强和磁化区间及小环面的[整数系数表](output/checks/bricks.json)。

[两角点旋转](paper/sections/junction_rotation.tex)引出平稳转移。[整行展开](paper/sections/markov_rows.tex)得到有限列递推，[双向展开](paper/sections/contour_rows.tex)把低温系数变换成非零场处的收敛级数。[方向估计](paper/sections/directional_mass.tex)给出平面协方差衰减率的下界和两种圆柱误差的上界，另附[算例](paper/appendices/markov_rows.tex)及[段数与区间表](output/checks/markov.json)。

[低温切口](paper/sections/wall_corner.tex)和[高温切口](paper/sections/bond_corner.tex)分别给出有限角矩阵各外幂的首个非零系数。[复温度圆盘](paper/sections/wall_analytic.tex)给出低温压强展开在实场上的一致误差界，含零场单侧导数。

[链测度的有限约束](paper/sections/zero_data.tex)仍允许不同的候选压强。在已证的低温衰减界下，[Borel 积分](paper/sections/zero_borel.tex)由全部单侧导数恢复磁化，深低温区可由[零场平面方盒](paper/sections/zero_box.tex)生成导数。

[一个选定的辅助耦合](paper/sections/zero_single.tex)足以逐个恢复活度展开的整数多项式，每阶使用有限多个响应。若耦合可随目标阶数而变，可以用[平方数量的响应](paper/sections/zero_moments.tex)或[一个高阶导数](paper/sections/zero_one.tex)。输入精度和生成成本随阶数增长。

[完整环场的两层极点系数](paper/sections/polar_second.tex)与[转移反演](paper/sections/polar_rebuild.tex)减少了重建方向系数所需的额外数据。[大面积公式](paper/sections/polar_area.tex)可给出十二阶内 317 项输入中的 38 项。[有限核验](paper/appendices/polar.tex)分别使用开边矩形与特征值插值。

[任意场阶](paper/sections/resonance_response.tex)及[单空位修正](paper/sections/resonance_gap.tex)给出极点系数，附[55 个精确分式](data/responses10.json)供比较。[联合独立性定理](paper/sections/resonance_independence.tex)覆盖所有响应阶数和多组外场代换。磁化的实变量结论要求两个耦合独立变化，正外场也要变化。

[逐行与逐键次数](paper/sections/resonance_profile.tex)确定最低键次数的候选项。[局部自旋行列式](paper/sections/resonance_segment.tex)和[单次切口分解](paper/sections/resonance_factor.tex)给出全部带符号的最低阶振幅。[独立赋权核验](paper/appendices/resonance.tex)分别检验端点及整条带。

[四阶场导数](paper/sections/spin_even.tex)一节处理两类偶数阶单位根。[联合独立性](paper/sections/spin_independence.tex)的证明要求两个方向的耦合独立，不覆盖各向同性对角线。

[最短对易子](paper/sections/spin_cost.tex)控制每个场次数至少需要的竖键数，得到[极点界](paper/sections/spin_selection.tex)及[磁化率的极点系数](paper/sections/spin_odd.tex)。[有限域表](data/loop12mod.json)可核对到十二阶。

[各向同性压强混合导数](paper/sections/mixed_derivatives.tex)的证明使用一整段低温系数。固定一个参数的推论要求相应指数参数超越，临界温度的特化未由此判定。

[分子约束](paper/sections/numerator_freedom.tex)计算给定极点首项等数据后还剩多少自由系数。[环展开的有限长度相消](paper/sections/loop_sweep.tex)给出关于阶数的二次长度上界。

[将外场移入顶点权](paper/sections/loop_variables.tex)后，可求出[分圆分母](paper/sections/loop_poles.tex)和[辅助粒子回返权](paper/sections/loop_xxz.tex)。[正场延拓](paper/sections/loop_lens.tex)与[直接圆盘](paper/sections/loop_disk.tex)给出压强、磁化的截断界。[九阶算例](output/checks/loop.json)也包括不能给出有效精度的样本。

[沿段数指标的最短递推](paper/sections/axis_recurrence.tex)给出[整系数表](data/axis8.json)及[各向同性多项式](data/axis17.json)。[有限长度相消](paper/sections/axis_sweep.tex)提供另一种有矩阵尺寸界的算法。[独立矩形计算](paper/appendices/axis_recurrence.tex)核对了 380 个位置。

[分方向压强系数的最简分母](paper/sections/axis_poles.tex)由[有限粒子运动](paper/sections/axis_walk.tex)与[两个真空共振](paper/sections/axis_exception.tex)确定。[计算附录](paper/appendices/axis.tex)用两种方法核对了 164 个极点首项。

利用[最近极点](paper/sections/rod_poles.tex)，可以限制独立参数下的[混合微分关系](paper/sections/rod_independence.tex)，并计算[大面积压强系数](paper/sections/high_area.tex)、[合并方向后的修正](paper/sections/area_diagonal.tex)和[一段正反演系数](paper/sections/inverse_band.tex)。[另一种推导](paper/appendices/high_area.tex)附独立的形状计数。

[横纵耦合独立时的反演方程](paper/sections/directional.tex)可按方向分组。每个横截面阶数只需[两条有限宽条带](paper/sections/rods.tex)。参见[复耦合无零域](paper/sections/complex_bonds.tex)、[反演求和](paper/sections/rod_resum.tex)和[计算细节](paper/appendices/directional.tex)。

[零场约束](paper/sections/envelopes.tex)给出多数规则放宽类的压强极值。[临界宽度](paper/sections/critical_width.tex)一节说明其信息限制，[压强多项式](paper/sections/folding.tex)利用零点谱正性改进充分阶数。[联合区域](paper/sections/joint.tex)处理同一谱下的两个响应量。仓库附[局部区间求值程序](scripts/eval_local.py)和[核对表](output/checks/field_bounds.json)。

[行转移](paper/sections/rows.tex)一节证明整张转移矩阵的幂和条带主本征向量在所有切口上的误差界。[七组压强与磁化区间](output/checks/transfer.json)附有整数张量，可直接复核。

[两矩阵变分公式](paper/sections/local.tex)将压强写成一列有限维极值的极限。[逐级严格增长](paper/sections/strict.tex)说明该公式不能在有限级终止。[单场磁化证明](paper/sections/response.tex)及[十二份试探核验](output/checks/local.json)给出相应的误差控制。

固定耦合和非零外场时，[最优压强误差](paper/sections/gap.tex)的负对数与维数的对数平方同阶。[构造局部试探](paper/sections/construct.tex)和[有理数求值](paper/sections/rational.tex)分别估计实数运算次数与位复杂度。

[单点收缩映射](paper/sections/scattering.tex)可构造不依赖外场的[回返算子](paper/sections/returns.tex)，并由[协方差展开](paper/sections/covariance.tex)估计球外响应总和。[回返矩复算](paper/appendices/returns.tex)附有[精确系数与小图检验](output/checks/returns.json)。

[偏移切口的估计](paper/sections/shift.tex)用于比较[压强最优误差与真实角谱尾](paper/sections/equivalence.tex)。在强场端，[首个遗漏项](paper/sections/first.tex)要计入该阶全部遗漏方向。[局部矩阵递推](paper/sections/series.tex)可直接产生压强系数，附有[有理数和模素数核验](output/checks/series.json)。

[矩阵乘积列算法](paper/sections/words.tex)允许在素数域中计算系数。由此重建了 [q = 1/2 处的 47 阶有理数矩](data/corner_words47.json)，并用[同一对极值函数](paper/sections/values.tex)求得[两组压强和磁化区间](output/checks/moments.json)。

[温度多项式重建](paper/sections/regenerate.tex)从局部矩阵出发，用 [462 组模运算数据](data/word46.json)恢复了[反演表](data/inverse46.json)及[压强表](data/pressure46.json)的全部 46 行。矩形算法另用不同节点复核了前 13 阶。

[归一化半行方程](paper/sections/half.tex)的解在换基和整体符号意义下唯一。[三个紧算子的三次方程](paper/sections/cubic.tex)用四次方迹表示压强与磁化。分类需要列映射的值域稠密，删去这一条件会出现压强严格偏低的解。

[有限字上的标量方程](paper/sections/angular.tex)逐阶给出压强系数。[首极点和两个核](paper/sections/kernels.tex)可以恢复增长率与不可约三元组。[系数程序](scripts/corner_scalar.py)的输入不含谱数据。

[连续正边界事件](paper/sections/runs.tex)给出标量更新方程，其正根严格落在收敛圆内。正文附有限条带证明。[计算附录](paper/appendices/runs.tex)说明如何重建 [24 个概率比](data/corner_boundary23.json)，列出[两种压强区间](output/checks/boundary.json)及模素数时首项抵消的核验修订。

[体内与边界的关联](paper/sections/bulk.tex)给出共同的指数衰减因子，并证明在该因子处边界协方差仍可加权求和。[平移连续段的矩](paper/sections/radius.tex)后可确定更新级数的精确收敛半径和压强误差比。未平移时需另验判据。

[精确边界矩](paper/sections/filter.tex)可用于计算有限阶压强界。最坏情形下界适用于更大的测度类。[次数比较](output/checks/filters.json)分别列出条件精度和示例测度上的检验。

[研究记录对照表](RECORDS.md)覆盖全部 299 份原始记录。论文和附录按数学问题组织。每项结论以正文写明的量词、假设和证明为准。尚待整理的记录不作为已证明的结果。项目没有宣称已经得到一般有场问题的闭式解。
