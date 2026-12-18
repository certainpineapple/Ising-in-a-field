# Sources and method attribution / 文献与方法归属

The following sources concern boundary constructions, tensor calculations, corner spectra and correlations. The links
identify the parts relevant to this project. A source for one ingredient does not establish
later consequences drawn in the manuscript.

| Source | Use and scope |
| --- | --- |
| T. D. Lee and C. N. Yang, [Statistical Theory of Equations of State and Phase Transitions. II. Lattice Gas and Ising Model](https://doi.org/10.1103/PhysRev.87.410) | Circle theorem and the complex-field setting for the ferromagnetic partition function. |
| J. Borcea and P. Brändén, [Lee–Yang Problems and the Geometry of Multivariate Polynomials](https://arxiv.org/pdf/0810.1007#page=5) | The finite-variable contraction used in Lee–Yang theory. We use a proof for the open unit disk. |
| D. Gamarnik and D. Katz, [Sequential cavity method for computing free energy and surface pressure](https://arxiv.org/abs/0807.1551) | Thermodynamic growth from local marginals in a modified sublattice. The specific step equation and its coefficient selection require their own argument. |
| J.-J. Duchamps, J. Pitman and W. Tang, [Renewal sequences and record chains related to multiple zeta sums](https://www.columbia.edu/~wt2319/Renewalseq.pdf#page=13) | Section 4, equations (4.4)–(4.5), reviews Kaluza's criterion for a log-convex sequence to be a renewal sequence. We derive nonnegativity and a radius bound directly from a spectral projection. |
| OpenAI, [Arithmetic tensor geometry, “Integrating the cut bounds”](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L483-L511) | Motivation for averaging a cost over cuts. That argument integrates logarithmic ranks over projected thresholds. Here we average monomial degrees of minors over discrete paths. |
| K. Okunishi, Y. Hieida and Y. Akutsu, [Universal asymptotic eigenvalue distribution of density matrices and the corner transfer matrices in the thermodynamic limit](https://arxiv.org/abs/cond-mat/9810239) | The log-squared scale for integrable examples and numerical evidence in other models. The finite-field estimates here require separate bounds. |
| G. Pisier, [Operator spaces and similarity problems, p. 440](https://emis.de/ft/10109#page=12) | Matrix norms defining the operator Hilbert space. The specific linear map and the thermodynamic formula are derived here. |
| Y.-b. Chan and A. Rechnitzer, [Accurate lower bounds on two-dimensional constraint capacities from corner transfer matrices](https://personal.math.ubc.ca/~andrewr/pubs/ctm_lb.pdf) | An example of using matrix-product trial vectors and a Rayleigh quotient for a growth rate. |
| J. L. Lebowitz and O. Penrose, [Decay of Correlations](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.31.749) | Exponential decay via a zero-free fugacity region for systems with a symmetric transfer matrix. |
| C. M. Fortuin, P. W. Kasteleyn and J. Ginibre, [Correlation inequalities on some partially ordered sets](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/fortuin_kasteleyn_ginibre.pdf) | Proposition 1 gives positive association under the lattice condition. The text proves the binary case used here. |
| J. L. Lebowitz, [GHS and other inequalities](https://www-fourier.ujf-grenoble.fr/~coquilll/files/Lebowitz_GHS74.pdf) | The duplicate-spin argument for nonpositive third cumulants in nonnegative fields. We give the finite-volume argument before comparing plus-pinned domains. |
| J. Fröhlich and P.-F. Rodriguez, [On cluster properties of classical ferromagnets in an external magnetic field](https://arxiv.org/abs/1512.05707) | Clustering in a nonvanishing uniform field. The manuscript derives its finite graph sum estimate separately. |
| R. J. Baxter, [Corner transfer matrices](https://doi.org/10.1016/0378-4371(81)90203-X), Physica A 106 (1981), 18–27 | Background on corner equations and series. The proofs of the range condition and the classification in this manuscript are given separately. |
| R. J. Baxter, [Exactly Solved Models in Statistical Mechanics, pp. 395–396](https://physics.anu.edu.au/research/ftp/_files/Exactly.pdf#page=406) | Section 13.8, especially equations (13.8.19)–(13.8.21), discusses the largest discarded eigenvalue as a truncation error estimate and the numerical evidence. |
| Y.-b. Chan, [Series expansions from the corner transfer matrix renormalization group method, Section 4](https://arxiv.org/pdf/1107.1677#page=15) | Leading omitted eigenvalue orders and series accuracy in the hard squares model. The manuscript treats the global Ising variational quotient and sums over ties. |
| S. Basu, R. Pollack and M.-F. Roy, [Algorithms in Real Algebraic Geometry, Theorems 2.76, 2.77 and 2.80](https://perso.univ-rennes1.fr/marie-francoise.roy/bpr-ed2-posted2.pdf#page=77) | Projection and quantifier elimination over real closed fields for the finite variational maximum and its algebraic selection. |
| I. Schur, [Über Potenzreihen, die im Innern des Einheitskreises beschränkt sind](https://doi.org/10.1515/crll.1917.147.205) | Classical Schur parameters for analytic disk maps. The manuscript proves the real endpoint and integration bounds used here. |

[Ott, Corollary 1.4](https://arxiv.org/pdf/1905.12928#page=5) supplies analyticity in the high-temperature phase. The explicit smaller sector follows from the deletion argument in the manuscript. The zero-field series uses [Onsager's expression as given by Viswanathan, equation (15)](https://arxiv.org/pdf/1411.2495#page=5).

[Orrick, Nickel, Guttmann and Perk](https://arxiv.org/abs/cond-mat/0103074) give context for the length of known susceptibility series. The finite external comparison uses the [OEIS A002906 main entry](https://github.com/oeis/oeisdata/blob/main/seq/A002/A002906.seq), fields S, T and U, Git blob `93b0538d1a6db57a6309ca2144f5d2ed102d25fa`. The susceptibility in the manuscript differentiates with respect to the dimensionless field. The coefficients in this repository are obtained by inversion.

The critical coupling uses the square-lattice result of [Beffara and Duminil-Copin](https://arxiv.org/abs/1006.5073). The limiting magnetization amplitude exists and is positive by [Camia, Jiang and Newman, Theorem 4](https://arxiv.org/pdf/1709.00582#page=4). The contour argument uses this real-axis result without assuming a correction exponent or a numerical amplitude.

[Caselle and Hasenbusch, Table 5](https://arxiv.org/pdf/hep-th/9911216#page=19) give the field-theory prediction used for comparison of critical magnetization amplitudes in lattice units. The linear systems and the rational sign certificates use no such value.

[Yang's spontaneous magnetization](https://doi.org/10.1103/PhysRev.85.808) fixes the ordered endpoint. The free-square argument is a cut inequality in the tradition of [Simon](https://doi.org/10.1103/PhysRevLett.44.547) and [Lieb](https://doi.org/10.1007/BF01982712). The manuscript gives a coloring argument that includes targets inside the cut, and obtains the susceptibility limit using finite-volume concavity.

[Kurtze and Fisher](https://doi.org/10.1103/PhysRevB.20.2785) connect the high-temperature edge and negative dimer activity. See [Godsil](https://doi.org/10.1002/jgt.3190050310) for matchings and walks, and [Watanabe, Lemma 9.12 and Proposition 9.16](https://arxiv.org/pdf/2612.02542#page=100) for the path-tree argument and the leading weak-coupling term on a fixed weighted graph. The manuscript proves two inequalities with constants independent of graph size.

The thermodynamic interpretation of the edge uses [Jiang and Newman, Theorem 1](https://arxiv.org/pdf/2210.03602#page=2). The Ursell monotonicity input is [Camia, Jiang and Newman](https://doi.org/10.1007/s00220-023-04693-x), with the [erratum to its proof](https://arxiv.org/abs/2611.09151).

The identification of matching moments with rooted returns uses the same
path tree as [Abért, Csikvári and Hubai, Theorem 2.2](https://arxiv.org/pdf/1405.6740#page=5).
[Butera and Pernici, Table I](https://arxiv.org/pdf/1206.0872#page=4) supplies
24 independent square-lattice dimer density coefficients for comparison. The
signed determinant uses the inverse polynomials in this repository. It does
not use a series estimate of the dimer singularity.

[Baker](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.20.990)
is an earlier reference for ferromagnetic Ising inequalities in a field.
[Golub and Meurant](https://web.stanford.edu/class/cme335/sccm93-07.pdf)
describe Gauss, Radau and Lobatto bounds. The proof here derives both
rules for the law of the squared cosine, with endpoint support supplied
separately by a zero-free sector.

For the low-temperature angular expansion see
[Biskup, Borgs, Chayes and Kotecký, equations (2.23) and (2.24)](https://arxiv.org/pdf/math-ph/0312041#page=11).
The [small and large contour strategy in Section 4](https://arxiv.org/pdf/math-ph/0312041#page=28)
is background for the [complex temperature disk](paper/sections/wall_analytic.tex).
Its numerical bounds are derived in the manuscript.
For the graph determinant see [Bass](https://doi.org/10.1142/S0129167X92000357).
The contour section proves the weighted closed-walk identity with reciprocal
edge weights and bounds the coefficient tails perimeter by perimeter.

[Jha, Section V, equations (16)–(18)](https://arxiv.org/pdf/2504.18744v2#page=6)
gives the chain kernels, inversion and atom, allowing signed weights.
The squared gap there is $1-u$ here. The manuscript gives explicit
temperature intervals for positivity and for its failure under a common
probability assumption. The lower bound on the logarithmic moment uses
the Lee–Yang imaginary-field solution in
[Matveev and Shrock, equation (2.23)](https://arxiv.org/pdf/hep-lat/9412105#page=6).

The finite-graph proof uses the two-copy decomposition and induction on
deletion ratios in the [Camia–Jiang–Newman erratum](https://arxiv.org/pdf/2611.09151#page=2).
That paper treats the expansion of separate imaginary fields at zero.
The saturation series here uses a common field and $x=1/\cosh^2 h$.
[Watanabe, Lemma 12.9 and Conjecture 12.11](https://arxiv.org/pdf/2612.02542#page=135)
relates single-site coefficients to zero moments and asks for a comparison
between covers. The bond derivative proof concerns fixed graphs.

For planar zero-field covariances the inputs are the
[diagonal Toeplitz formula](https://arxiv.org/pdf/1307.5913#page=3),
[Basor and Widom, equation (1)](https://arxiv.org/pdf/math/9909010#page=1),
and equality of even correlations in zero-field Gibbs states by the
[Aizenman–Higuchi theorem](https://arxiv.org/abs/1003.6034).
The proof includes the reflection comparison used in
[Messager–Miracle-Solé monotonicity](https://arxiv.org/pdf/1912.07973#page=23).
[Duminil-Copin, Goswami and Raoufi](https://arxiv.org/abs/1808.00439)
discuss exponential clustering in the different dimensions.
For low-temperature nonanalyticity see
[Friedli and Velenik, Section 3.10.9](https://www.unige.ch/~velenik/smbook/Statistical_Mechanics_of_Lattice_Systems.pdf#page=174).

The real-axis input for the scaled zeros is
[Kotecký and Medveď, Proposition 2.1, Theorem 3.2 and (3.9)](https://www.cts.cuni.cz/~kotecky/publ/KM.pdf#page=7).
Their boundary spins are negative. The manuscript reverses spins and
multiplies their field by the inverse temperature before analyzing
complex fields. The thermodynamic limit is taken at fixed scaled field.

The direct critical construction takes its real-axis asymptotic from
[Camia, Jiang and Newman, Theorem 4](https://arxiv.org/pdf/1709.00582#page=4).
The lattice prediction in [Caselle and Hasenbusch, Table 8](https://arxiv.org/pdf/hep-th/9911216#page=42)
is a comparison only. The disordered spectral support argument uses
[Ott, Corollary 1.4](https://arxiv.org/pdf/1905.12928#page=5).

[Ott, Theorem 1.2](https://arxiv.org/pdf/1810.06869#page=2) supplies existence
and positivity of the directional inverse correlation length. The double-cover
expansion, real-field comparison and the separate coefficient questions are
in [Watanabe, Theorems 4.2 and 6.9 and Section 12](https://arxiv.org/pdf/2612.02542#page=135).
The ratio argument covers compositions of two-sheeted lifts. Its rooted
consequence has a cycle restriction. For torus bounds we use the
[zero-field products of Ivashkevich, Izmailian and Hu, equations (3)–(5)](https://arxiv.org/pdf/cond-mat/0102470#page=3),
tracking the sign of the zero mode across the transition in the proof.

[Luo and Tian, equations (29)–(34)](https://arxiv.org/pdf/2611.08033#page=5) give the leading even half-perimeter coefficients. Their [absolute cluster bound (47)](https://arxiv.org/pdf/2611.08033#page=7) is an external input to the analytic remainder estimate for the reversed polynomials. The two-direction coefficient identities have finite proofs in the manuscript. For the perimeter-constrained polygon problem see [Prellberg and Owczarek, Corollary 2.3](https://arxiv.org/pdf/cond-mat/9809156#page=6). The differential result at fixed field in the isotropic model in [Luo and Tian](https://arxiv.org/abs/2611.08033) should be distinguished from the independent-coupling argument here.

On the isotropic square lattice, [Luo and Tian on droplets](https://arxiv.org/abs/2610.20569)
and [their fixed-field theorem](https://arxiv.org/pdf/2611.08033#page=4)
address differential transcendence in the coupling. The manuscript also
examines joint relations after taking mixed derivatives. Compare the
linearization and degree arguments in [Li, Li, Qi and Sun, Section 2.4](https://arxiv.org/pdf/2612.02396#page=8)
and [Lemma 3.7](https://arxiv.org/pdf/2612.02396#page=17) for a three-dimensional
model. For real analyticity use [Ott, Corollary 1.4](https://arxiv.org/pdf/1905.12928#page=5).
The example with algebraic positive coupling uses Lindemann's theorem,
as stated in [Popescu, Corollary 3.2](https://arxiv.org/pdf/2306.14352#page=16).

The removal of degree-one vertices is the generalized-loop expansion of
[Chertkov and Chernyak](https://arxiv.org/pdf/cond-mat/0601487#page=2).
The polynomial vertex weights specialize [Watanabe and Fukumizu, Theorem 3](https://arxiv.org/pdf/0808.1155#page=11).
For the zero-momentum product eigenvector in gap coordinates see
[Fischbacher and Stolz, Section 5 and Eq. (5.48)](https://arxiv.org/pdf/1309.1858#page=19).
The manuscript derives the return weights in its own normalization.

[Jaekel and Maillard, Section 2.2](https://www.lptmc.jussieu.fr/files/maillard/Inverse_jav16i9p1975.pdf#page=4) discuss transfer-matrix inversion for the anisotropic square-lattice model in a field. Here the eigenvalue branches are identified as formal series at one frozen direction.

The study of directional susceptibility coefficients and poles draws on
[Guttmann and Enting](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.76.344),
[Guttmann's seminar](https://algo.inria.fr/seminars/sem96-97/guttmann.html)
and [Orrick et al., Section 3](https://arxiv.org/pdf/cond-mat/0103074#page=17).
For finite periodic lattices compare the spin matrix elements of
[Bugrij and Lisovyy](https://arxiv.org/abs/0708.3625) and the form factors of
[Iorgov and Lisovyy](https://arxiv.org/abs/1012.2856). The manuscript derives
the open-strip minor and root multipliers directly. These coefficient
identities alone do not establish a natural boundary at fixed coupling.

For the question concerning differential algebraicity of the isotropic
susceptibility see [Guttmann, Jensen, Maillard and Pantone](https://arxiv.org/abs/1607.04168).
Our joint argument for the second and fourth field derivatives considers
the two coupling directions independently. It uses the first poles and
the polynomial linearization discussed above.

The fixed-response polynomial complexity bound uses the planar determinant
identity of [Aizenman and Warzel, Theorem 4.1](https://arxiv.org/pdf/1709.06052#page=9).
The implemented rectangle recurrence uses integer parity counts. Compare
the isotropic series with [Butera and Comi, Section IV](https://arxiv.org/pdf/hep-lat/0204007#page=7)
and [Section VI](https://arxiv.org/pdf/hep-lat/0204007#page=16), square lattice
with spin one half. The reference file and coefficient digests are described
in [the verification guide](VERIFICATION.md#physical-response-tables).

### Independent complex fields and cyclic gluing

[Borgnia, Chung and Shapiro, Conjecture 1.2](https://arxiv.org/pdf/2609.25348v1#page=3)
poses the near-critical gap question in a real background. We use their
[conditional comparison](https://arxiv.org/pdf/2609.25348v1#page=7) and
[zero-field block estimate](https://arxiv.org/pdf/2609.25348v1#page=12).
The [block argument](paper/sections/field_blocks.tex) gives the phase
reconstruction and its norm estimate. It uses
[Ding, Song and Sun, Theorem 1.1 and Corollary 1.3](https://arxiv.org/pdf/2107.09243#page=2)
at real fields. For critical fluctuations compare
[Camia, Garban and Newman, Proposition 3.5](https://arxiv.org/pdf/1205.6610#page=26)
and [Chelkak, Hongler and Izyurov, Theorem 1.2](https://arxiv.org/pdf/1202.2838#page=6).
[Watanabe, Lemma 2.25](https://arxiv.org/pdf/2612.02542#page=14)
uses a nonnegative real background and its own domain for the imaginary field.

The [many-sheet argument](paper/sections/cone_gap.tex) uses
[ordinary planar subcritical decay](https://arxiv.org/abs/1502.03050)
and [random-cluster comparison and conditioning](https://arxiv.org/pdf/1111.0144#page=8).
The single-branch-face geometry and the estimate in the sheet direction
are treated in the manuscript.

### Weighted codes and adjacent widths

The [Gaussian cut formula in Appendix A](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6482-L6524)
uses logarithmic ranks. The [weighted cut calculation](paper/sections/strip_gap.tex)
uses the largest squared singular value after normalization. The spin
expansion is related to [Jerrum and Sinclair](https://doi.org/10.1137/0222066).
[Marcus and Pavlov, Theorem 7.2](https://cs.du.edu/~rpavlov/MRFpaperFinal.pdf#page=26)
prove exponential convergence of strip differences under a mixing condition.
[Shao and Shi](https://doi.org/10.4230/LIPIcs.ITCS.2026.114) study local
approximation algorithms using the Lee–Yang region.

### From low-temperature counts to two-point interpolation

[Ferer](https://doi.org/10.1103/PhysRevB.2.4616) studies high-temperature constraints
on fugacity coefficients. [Enting](https://doi.org/10.1071/PH780515) discusses the
relation between low- and high-temperature series. The [common sign average](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2215-L2221)
motivates squaring the two eigenvalues. The disk curve belongs to the flat
geodesics described by [Agler, Lykova and Young](https://arxiv.org/pdf/2012.03304).
The [curve proof](paper/sections/temperature_curve.tex) derives the necessary
extremal and positivity properties explicitly. For decimal inputs, see the
rounding specifications for [exp](https://docs.python.org/3/library/decimal.html#decimal.Decimal.exp)
and [ln](https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln).

The [four-mass calculation](paper/sections/four_anchors.tex) uses the same
[imaginary-field formula, equation (2.23)](https://arxiv.org/pdf/hep-lat/9412105#page=6)
as the chain exclusion. The [uniform approximation](paper/sections/uniform_field.tex)
uses the ordered-phase covariance sum. For comparison,
[Camia, Garban and Newman, Theorem 1.1](https://arxiv.org/pdf/1205.6612#page=2)
bounds the magnetization at the critical coupling.

For the [shared-measure bounds](paper/sections/shared_measure.tex) see
[Baker](https://doi.org/10.1103/PhysRevLett.20.990) and the
[discussion of the magnetization representation](https://www.math.utah.edu/~golden/resources/pubs/golden_cbt_1997.pdf#page=2).
[Cho and Sun](https://arxiv.org/abs/2309.01016) impose probability bounds
and Markov chain invariance in a hierarchy for the lattice Ising model.
The [separation theorem](paper/sections/moment_witness.tex) here concerns
a particular class of probability measures on the zero set. It does not
bound what could follow from adding spin identities.

For [low-temperature density and moment widths](paper/sections/ordered_moments.tex),
[Biskup and coauthors, Proposition 2.4](https://arxiv.org/pdf/math-ph/0304007#page=12)
give a general line density result. [Van Assche, Turchetti and Bessis](https://doi.org/10.1007/BF01010573)
studied orthogonal polynomials for the Lee–Yang measure numerically.
The two-sided density bound here uses explicit closed-walk sums.

The [scored exterior power theorem](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6916-L6929)
gives the expected maximum used in [the temperature test](paper/sections/scored_exterior.tex).
[Andrews and Mallows](https://doi.org/10.1111/j.2517-6161.1974.tb00989.x)
discuss normal scale mixtures. We derive the common scale and the
vanishing Fourier coefficients explicitly, using the
[product for the hyperbolic sine](https://dlmf.nist.gov/4.36.E1),
[beta integral](https://dlmf.nist.gov/5.12.E1),
[reflection formula](https://dlmf.nist.gov/5.5.E3) and
[nonvanishing of the gamma function](https://dlmf.nist.gov/5.2).
[Ott, Corollary 1.4](https://arxiv.org/pdf/1905.12928#page=5)
supplies local analyticity of the pressure.

For [sublattice summation](paper/sections/decimation.tex) we derive the
zero-field double integral directly from the [series](paper/sections/weak.tex).
The [column probe](paper/sections/pressure_probe.tex) uses the
[determinant sectors and finite-copy estimate](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6871-L6929).
The acceptance bound uses reflection of a single block and a likelihood
ratio under that reflected law.

The [binary probe](paper/sections/local_codes.tex) uses the
[Gaussian cut formula for subgroup tensors](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6482-L6524).
[Arratia and DeSalvo](https://arxiv.org/abs/1110.3856v7) give the
probabilistic divide-and-conquer method. [Gamarnik and Katz](https://arxiv.org/abs/0807.1551)
give the sequential cavity method. The recursion, validity test
and radius estimates are proved for the regions used here.
The [alternate angular probe](paper/appendices/local_codes.tex)
uses the [mean-width normalization](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L757-L765).

For [four spins on a face](paper/sections/four_spin.tex),
[Aizenman, Duminil-Copin, Tassion and Warzel, equation (1.7)](https://arxiv.org/pdf/1801.04960#page=5)
relate the Pfaffian defect to disjoint connections. Our proof uses the
field vertex and separates the complementary graph to estimate the
defect. The two endpoint terms in the [response estimate](paper/sections/bond_response.tex)
also follow from GHS. We give the deletion calculation for the six
additional neighboring sites. For the [pressure comparisons](paper/sections/branched.tex)
see [Chertkov and Chernyak](https://arxiv.org/abs/cond-mat/0601487)
and [Watanabe and Fukumizu](https://arxiv.org/abs/0808.1155) for the loop
series and [Ruozzi](https://arxiv.org/abs/1202.6035) for the general
Bethe lower bound under log-supermodularity.

The [transverse comparison](paper/sections/transverse.tex) uses the
existence of the correlation length norm from [Ott, Theorem 1.2](https://arxiv.org/pdf/1810.06869#page=2).
For the mass scale and decay of individual near-critical covariances
see [Camia, Jiang and Newman](https://arxiv.org/abs/1707.02668v4),
[Klausen and Raoufi](https://arxiv.org/abs/2105.13673v3), and
[Jiang and Klausen](https://arxiv.org/abs/2512.07554v2).
The [finite comparison](paper/sections/screening.tex) changes the whole
boundary. Its zero-field inputs are [Chelkak, Izyurov and Mahfouf, Theorem 4.13](https://arxiv.org/pdf/2104.12858#page=36)
and [Chelkak, Hongler and Izyurov, Theorem 1.2](https://arxiv.org/pdf/1202.2838v3#page=6).
Equations (1.4) and (1.5) of the latter give the disk sign sum.

[Camia, Jiang and Newman, Theorem 4](https://arxiv.org/pdf/1709.00582#page=4)
supplies existence of the positive critical amplitude.
[Caselle and Hasenbusch, Table 5](https://arxiv.org/pdf/hep-th/9911216#page=19)
gives a field-theory prediction in lattice units for comparison only.
The [enclosure](paper/sections/amplitude_bounds.tex) uses
[NIST 25.2.9](https://dlmf.nist.gov/25.2.E9) for the Euler–Maclaurin
remainder. For finite planar zero-field moments we use the
[Kac–Ward identity, Theorem 4.1](https://arxiv.org/pdf/1709.06052#page=9).

The [plane kernel](paper/sections/plane_kernel.tex) uses the symmetric
state identified by [Raoufi, Theorem 1](https://arxiv.org/pdf/1710.07608#page=3).
For the four signed torus sectors see [Chelkak, Cimasoni and Kassel,
Theorem 4.2 and Corollary 4.3](https://arxiv.org/pdf/1507.08242v3#page=39)
and [Cimasoni, Definition 1](https://arxiv.org/pdf/1004.3158v2#page=4).
The [shared signs](paper/sections/sign_projection.tex) use the cancellation
in [OpenAI's projection proof](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2215-L2221).
The critical diagonal benchmark is [Wu's formula, Theorem A.3](https://arxiv.org/pdf/1904.09168v4#page=35).

The [cylinder rate](paper/sections/cylinder_mass.tex) uses [Watanabe's double
cover expansion](https://arxiv.org/pdf/2612.02542#page=31), derived in
[the cover section](paper/sections/covers.tex). [Ott's weak mixing
theorem](https://arxiv.org/pdf/1905.12928#page=5) controls an interior
pair. For a site beside a fixed row we use the square mixing theorem
of Martinelli, Olivieri and Schonmann as stated in
[Anand and Jerrum, Theorem 3.1](https://ems.press/content/serial-article-files/52210#page=8).
The axial asymptotic is [Ott, Theorem 1.3 and Section 4](https://arxiv.org/pdf/1810.06869#page=2).
For field theory and numerical finite-size corrections see
[Caselle and Hasenbusch](https://arxiv.org/abs/hep-th/0204088v2)
and [Grinza and Rago](https://arxiv.org/abs/cond-mat/0210046v2).

For [random positive marks](paper/sections/dilution.tex) and
[independently sampled fields](paper/sections/sparse_angle.tex) see
[Caravenna, Sun and Zygouras, equation (3.34) and Theorem 3.14](https://fcaraven.github.io/download/papers/csz-final-rev.pdf#page=25)
for a zero-field nearest-distance bound and the random-field scaling
problem. Our mark law includes hard pins. The squared cosine follows
the [Frobenius cosine for shared labels](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2206-L2221).
The limits use the critical magnetic amplitude from Camia, Jiang and
Newman and the boundary comparison proved here.

The [linear signs](paper/sections/shared_sign_codes.tex) use binary
characters. For parity constraints in discrete integration see
[Ermon, Gomes, Sabharwal and Selman](https://proceedings.mlr.press/v32/ermon14.html).
For the [two-layer comparison](paper/sections/plasma.tex) see
[Dubédat, Theorem 4](https://arxiv.org/pdf/1112.4399#page=23) on plane
bosonization and [Junnila, Saksman and Webb, Theorems 1.5 and 1.6](https://arxiv.org/pdf/1806.02118#page=9)
on bounded domains. We obtain the plane normalization from disk
moments and a switching bound. The uniform boundary comparison uses
[Duminil-Copin, Hongler and Nolin, Corollary 17](https://arxiv.org/pdf/0912.4253#page=24).
The numerical estimates that use [Šamaj and Travěnec, equations (42), (45′) and (46)](https://arxiv.org/pdf/cond-mat/0004021#page=16)
are conditional on their identification with the neutral square pressure.
See [Bauerschmidt and Webb](https://arxiv.org/pdf/2010.07096#page=10)
for discussion of infinite-volume inputs. The [pair correction](paper/sections/block_projection.tex)
uses the critical lattice two-point normalization and GKS.

The [four-layer construction](paper/sections/rotation_filter.tex) takes
its sign-averaging idea from the [shared-label projection in Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2215-L2221).
The proof works in exterior algebra. For stability and related
fermion results see [Borcea and Brändén, Section 8](https://arxiv.org/pdf/0809.3087#page=22)
and [Rayudu, Misawa, Zhao and Takahashi](https://arxiv.org/abs/2609.23942).
The [successive averages](paper/sections/rotation_pressure.tex) use a
specific square-grid order and a separate proof of each closed sign.
For approximation in the Lee–Yang region compare
[Liu, Sinclair and Srivastava, Theorem 1.1](https://arxiv.org/pdf/1704.06493#page=3)
and [Shao and Shi](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2026.114).

The [midpoint construction](paper/sections/polar_chains.tex) uses a
two-leg decoration transformation. See [Rojas and de Souza, equation (31)](https://arxiv.org/pdf/1102.2200#page=6)
and [Strečka and Jaščur](https://arxiv.org/abs/1511.03031).
For analyticity and exponential decay see
[Penrose and Lebowitz](https://sites.math.rutgers.edu/~lebowitz/PUBLIST/jll.pub_115.pdf).
The [second expansion](paper/sections/polar_rotations.tex) uses the
shared sign on the two ports of a vertical edge. Related work includes
[Pollet, Kiselev, Prokof'ev and Svistunov on Grassmann variables](https://arxiv.org/abs/1605.01953)
and [Rossi on connected determinants](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.119.045701).
The proofs derive the finite interpolation, its disk of analyticity
and the momentum rules for the square lattice here.

For [adaptive cuts](paper/sections/sparse_sectors.tex), compare
[Enting, Guttmann and Jensen](https://arxiv.org/abs/hep-lat/9410005)
on the finite-lattice method for spin one and
[Nederlof](https://arxiv.org/abs/1904.11285) on counting planar patterns.
[Chan, pp. 2–3](https://arxiv.org/pdf/1107.1677#page=3) discusses a
square-root exponent for corner transfer series. The proof here
counts a cut-selection recursion, including tie resolution and
propagation of budgets. It does not settle the complexity of
corner transfer renormalization.

The [three-color argument](paper/sections/color_tensors.tex) uses the
[planar spectral functionals and two-error estimate](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L219-L252),
[correlation estimate for shared labels](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2205-L2214)
and [modular spectral plane](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L5129-L5140)
of OpenAI. The block decomposition, change of basis and count of
crossing labels are proved in the manuscript. The estimates after
a change of basis require the stated norm and divisibility conditions
in that basis.

[Agler and Young](https://doi.org/10.1112/blms/33.2.175) motivate the
[determinant interpolation](paper/sections/junction_rotation.tex).
The norm calculation and pinned-site extremal argument are included.
For the [two-direction expansion](paper/sections/contour_rows.tex)
compare the field polynomials of [Jensen, Guttmann and Enting](https://arxiv.org/pdf/cond-mat/9604080#page=3)
and the rectangular sublattices in
[Arisue and Tabata](https://arxiv.org/pdf/cond-mat/9704148#page=3).
These papers concern higher spins and the Potts model respectively.
The [chain calculation](paper/sections/markov_rows.tex) starts from
the ordinary two-state transfer matrix.

[Ott, Theorem 1.2](https://arxiv.org/pdf/1810.06869#page=2)
states existence of the directional rate under the symmetries on
page one. The [directional proof](paper/sections/directional_mass.tex)
uses conditional association and subadditivity to include unequal
couplings. See [Fröhlich and Rodriguez](https://arxiv.org/abs/1512.05707)
for the use of Lee–Yang analyticity in decay estimates. The explicit
cylinder bounds use vanishing in two independent parameters.

## 中文说明

Biskup 等人的[命题 2.4](https://arxiv.org/pdf/math-ph/0304007#page=12)讨论零点线密度。
Van Assche、Turchetti 和 Bessis 数值研究了 Lee–Yang 测度的正交多项式。
文中的[低温矩宽度](paper/sections/ordered_moments.tex)使用闭游走计数所得的双侧密度界。

[跨场约束](paper/sections/shared_measure.tex)所用磁化表示的背景见 Baker 及上方链接。
Cho 与 Sun 的方法施加概率界与马尔可夫链不变性。[宽度分离定理](paper/sections/moment_witness.tex)针对指定的零点测度约束，加入自旋恒等式后可推到何种精度仍未确定。

[四点计算](paper/sections/four_anchors.tex)的虚场公式与排除正权链表示时相同。
[全域逼近](paper/sections/uniform_field.tex)使用有序相协方差总和。
作为对照，Camia、Garban 和 Newman 的[定理 1.1](https://arxiv.org/pdf/1205.6612#page=2)给出临界耦合处的磁化界。

Ferer 研究高温对称性对逸度系数的限制，Enting 讨论高低温展开的联系。
算术张量几何中的共享符号平均启发了对两个特征值取平方的做法。
这里的曲线属于 Agler、Lykova 和 Young 所讨论的平坦测地线。
[温度曲线一节](paper/sections/temperature_curve.tex)直接证明用到的极值和正性结论。
十进制输入和输出所依赖的 Python 舍入说明见上方链接。

[外幂评分定理](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6916-L6929)给出[倍温检验](paper/sections/scored_exterior.tex)的期望最大值公式。正态尺度混合可参见 Andrews 与 Mallows。共同尺度的构造和傅里叶系数消失的推导见正文，所用特殊函数恒等式见上列 DLMF 条目。压强局部解析性用 Ott 推论 1.4。

[子格求和](paper/sections/decimation.tex)所用零场二重积分在文中由[级数](paper/sections/weak.tex)推出。[单列探测](paper/sections/pressure_probe.tex)使用[扇区定义和有限拷贝估计](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6871-L6929)。接受率界由反射单块后的似然比给出。

[二元码探测](paper/sections/local_codes.tex)的输入是子群张量的高斯切割公式。概率分治方法见 [Arratia 与 DeSalvo](https://arxiv.org/abs/1110.3856v7)，逐点条件化见 [Gamarnik 与 Katz](https://arxiv.org/abs/0807.1551)。递归、比特有效性和半径误差均针对所用区域给出证明。[角度构造](paper/appendices/local_codes.tex)还用到[平均宽度的归一化](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L757-L765)。

[四点偏差](paper/sections/four_spin.tex)与不交连接的关系见 [Aizenman 等人式 (1.7)](https://arxiv.org/pdf/1801.04960#page=5)。本文分离经过场顶点的分量及余图，估计其权重。[单键响应](paper/sections/bond_response.tex)中的端点项也来自 GHS，另给出六个外侧邻点的删键估计。[压强比较](paper/sections/branched.tex)使用 [Chertkov 和 Chernyak](https://arxiv.org/abs/cond-mat/0601487)、[Watanabe 和 Fukumizu](https://arxiv.org/abs/0808.1155) 的环展开。一般对数超模模型的 Bethe 下界见 [Ruozzi](https://arxiv.org/abs/1202.6035)。

[横向协方差比较](paper/sections/transverse.tex)采用 [Ott 定理 1.2](https://arxiv.org/pdf/1810.06869#page=2) 的逆关联长度范数。临界附近的质量尺度和单对协方差衰减见 [Camia、Jiang 和 Newman](https://arxiv.org/abs/1707.02668v4)、[Klausen 和 Raoufi](https://arxiv.org/abs/2105.13673v3) 及 [Jiang 和 Klausen](https://arxiv.org/abs/2512.07554v2)。[有限方盒比较](paper/sections/screening.tex)同时改变整圈边界。零场渐近取自 [Chelkak、Izyurov 和 Mahfouf 定理 4.13](https://arxiv.org/pdf/2104.12858#page=36) 及 [Chelkak、Hongler 和 Izyurov 定理 1.2](https://arxiv.org/pdf/1202.2838v3#page=6)，圆盘的符号求和使用后者的式 (1.4) 和 (1.5)。

临界振幅存在且为正由 [Camia、Jiang 和 Newman 定理 4](https://arxiv.org/pdf/1709.00582#page=4) 给出。[Caselle 和 Hasenbusch 表 5](https://arxiv.org/pdf/hep-th/9911216#page=19) 中晶格单位的场论预测仅供对照。[有理区间](paper/sections/amplitude_bounds.tex)采用 [NIST 25.2.9](https://dlmf.nist.gov/25.2.E9) 控制 Euler–Maclaurin 余项。平面零场有限矩计算使用 [Kac–Ward 恒等式定理 4.1](https://arxiv.org/pdf/1709.06052#page=9)。

[平面核](paper/sections/plane_kernel.tex)使用 [Raoufi 定理 1](https://arxiv.org/pdf/1710.07608#page=3) 确定对称态。环面四个带符号扇区见 [Chelkak、Cimasoni 和 Kassel 定理 4.2 及推论 4.3](https://arxiv.org/pdf/1507.08242v3#page=39) 及 [Cimasoni 定义 1](https://arxiv.org/pdf/1004.3158v2#page=4)。[共享符号](paper/sections/sign_projection.tex)用到 [OpenAI 投影证明](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2215-L2221)中的消去方法。对角临界基准值见 [Wu 公式定理 A.3](https://arxiv.org/pdf/1904.09168v4#page=35)。

[圆柱衰减率](paper/sections/cylinder_mass.tex)使用[覆盖章节](paper/sections/covers.tex)中推导的 [Watanabe 二重覆盖展开](https://arxiv.org/pdf/2612.02542#page=31)。内部两点使用 [Ott 的弱混合定理](https://arxiv.org/pdf/1905.12928#page=5)。紧邻固定行的单点使用 Martinelli、Olivieri 和 Schonmann 的方形强混合定理，见 [Anand 和 Jerrum 定理 3.1](https://ems.press/content/serial-article-files/52210#page=8)。轴向渐近见 [Ott 定理 1.3 和第 4 节](https://arxiv.org/pdf/1810.06869#page=2)。场论和有限尺寸数值修正见 [Caselle 和 Hasenbusch](https://arxiv.org/abs/hep-th/0204088v2) 及 [Grinza 和 Rago](https://arxiv.org/abs/cond-mat/0210046v2)。

[随机正场](paper/sections/dilution.tex)及[独立抽样](paper/sections/sparse_angle.tex)可对照 [Caravenna、Sun 和 Zygouras 的式 (3.34) 及定理 3.14](https://fcaraven.github.io/download/papers/csz-final-rev.pdf#page=25)中的零场最近距离界和随机场尺度极限。这里的标记分布包含硬钉正。夹角沿用[共享标签的 Frobenius 夹角](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2206-L2221)，极限使用 Camia、Jiang 和 Newman 给出的临界磁化振幅及本文证明的边界比较。

[共享符号](paper/sections/shared_sign_codes.tex)的奇偶校验背景见 Ermon 等。[双层比较](paper/sections/plasma.tex)的平面玻色化及有界域结果分别参见 Dubédat 与 Junnila 等。这里用圆盘矩与切换估计确定平面归一化，用 Duminil-Copin、Hongler 和 Nolin 的推论 17 处理体积极限。[点对修正](paper/sections/block_projection.tex)用临界两点归一化和 GKS。套用 Šamaj 与 Travěnec 公式的估值取决于中性方盒压强的认同，无限体积输入的讨论见 Bauerschmidt 与 Webb。

[四层实旋转](paper/sections/rotation_filter.tex)的符号平均思路来自算术张量几何的共享标签投影。外幂计算、偏置稳定性和方格闭路符号均在文中证明。一般稳定性与费米子结果见 Borcea 和 Brändén 及 Rayudu 等。[逐次平均符号](paper/sections/rotation_pressure.tex)所需的局部数据仍随阶数增长。李–杨区域的近似算法可对照 Liu、Sinclair 和 Srivastava 及 Shao 和 Shi。

[中点构造](paper/sections/polar_chains.tex)使用两支路装饰变换，见 Rojas 和 de Souza 式 (31) 以及 Strečka 和 Jaščur 的综述。解析性与指数衰减见 Penrose 和 Lebowitz。[二维行列式展开](paper/sections/polar_rotations.tex)在每条竖键的两端口上共用符号。相关 Grassmann 展开见 Pollet 等，连通行列式方法见 Rossi。本文推导方格上的插值、无零域与动量规则。

[自适应切线](paper/sections/sparse_sectors.tex)可对照[自旋一有限晶格法](https://arxiv.org/abs/hep-lat/9410005)、[平面图案计数](https://arxiv.org/abs/1904.11285)和 [Chan 第 2–3 页](https://arxiv.org/pdf/1107.1677#page=3)对角转移级数复杂度的讨论。本文计算的是切线选择递归的代价。

[三色张量](paper/sections/color_tensors.tex)直接调用 OpenAI 的[平面谱泛函与双误差定理](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L219-L252)、[共享标签相关性定理](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2205-L2214)和[模谱平面存在性](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L5129-L5140)。分块、换基、标签计数在文中证明，范数与整除条件均在指定的新基中使用。

[两角点行列式](paper/sections/junction_rotation.tex)受 [Agler 和 Young](https://doi.org/10.1112/blms/33.2.175) 启发，文中直接证明范数界和固定一点的极值性质。[双向展开](paper/sections/contour_rows.tex)的先例包括[高自旋模型的场多项式](https://arxiv.org/pdf/cond-mat/9604080#page=3)和 [Potts 模型的矩形组合](https://arxiv.org/pdf/cond-mat/9704148#page=3)。

[Ott 定理 1.2](https://arxiv.org/pdf/1810.06869#page=2)使用该文第一页的对称性假设。[方向衰减率](paper/sections/directional_mass.tex)用条件关联不等式和次可加性另证横纵耦合不等时的存在性。以 Lee–Yang 解析性证明衰减的先例见 [Fröhlich 和 Rodriguez](https://arxiv.org/abs/1512.05707)。

[算术张量几何附录 A](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6482-L6524)的高斯切割公式使用对数秩。[带权切割](paper/sections/strip_gap.tex)使用归一化后的最大奇异值平方。自旋的子图展开见 Jerrum 与 Sinclair。Marcus 与 Pavlov 在混合性条件下证明了相邻条带差的指数收敛。Shao 与 Shi 研究了利用李–杨区域的局部近似算法。

[Borgnia、Chung 与 Shapiro 的猜想 1.2](https://arxiv.org/pdf/2609.25348v1#page=3)提出实背景下的近临界无零区问题。本文采用该文引理 4.2 和 5.2 的实条件比较和零场分块界，给出复相位重建与范数估计。实场比较还使用 Ding、Song 与 Sun 的定理 1.1 及推论 1.3。临界涨落可用 Camia、Garban 与 Newman 的命题 3.5，或由 Chelkak、Hongler 与 Izyurov 的定理 1.2 推出。Watanabe 的引理 2.25 取非负实背景，虚场有其指定范围。多片拼接部分先用普通平面亚临界衰减，再用随机簇比较及条件化处理单分支面上的片号方向。

固定响应次数的多项式复杂度论证使用 Aizenman 与 Warzel 的平面行列式恒等式。复算程序使用整数奇偶计数，比较对象为 Butera 与 Comi 第四节与第六节中正方格自旋二分之一的两组展开。

各向同性磁化率的微分代数性问题见 Guttmann、Jensen、Maillard 与 Pantone。本文关于二阶、四阶场导数的联合论证用到了两个独立的耦合变量。

各向异性磁化率方向展开与极点的研究见 Guttmann 与 Enting、Guttmann 的报告及 Orrick 等第三节。周期格点上自旋矩阵元的先例见 Bugrij 与 Lisovyy、Iorgov 与 Lisovyy。本文从开边条带的子式推导单位根处的系数。仅凭这类系数恒等式无法断定固定耦合时的自然边界。

高温边缘和负二聚体活度的联系见 Kurtze 与 Fisher。路径树及固定加权图的弱耦合首项分别见 Godsil 与 Watanabe 的相关工作。正方晶格的首零点极限引用 Jiang 与 Newman 定理 1，并列出其所用的 Ursell 函数单调性论证和相应勘误。

低温端点取自 Yang 的自发磁化公式。高温自由方盒所用的切割不等式与 Simon 和 Lieb 的工作相关。本文给出包含切割内部点的图着色证明，并用有限体积凹性确定磁化率极限。

临界振幅的场论对照值来自 Caselle 与 Hasenbusch 表 5 的晶格单位。线性方程组和有理数符号证书均未用这个数值作输入。

临界耦合使用 Beffara 与 Duminil-Copin 的正方晶格结论。Camia、Jiang 与 Newman 的定理 4 给出临界磁化振幅极限的存在性和严格正性。由实轴转到复平面的积分论证未假定修正指数或振幅的数值。

高温压强的解析性取自 Ott 的推论 1.4，显式扇形界由正文的删点论证给出。零场级数采用 Viswanathan 文中式 (15) 所列的 Onsager 公式。Orrick 等人的论文说明已有磁化率级数的长度。外部对照使用 OEIS A002906 主条目中 S、T、U 三行的摘要，仓库中的系数从反演方程计算。

李–杨定理给出复场零点的约束。多变量收缩可在开单位圆盘上直接证明。利用修改后的子格上局部边缘概率求自由能的方法见 Gamarnik 与 Katz。OpenAI 的切割积分启发了本文对路径取平均的论证。此处每一层要控制的是子式中单项式的活度次数。角谱随序号对数平方衰减的尺度已有文献依据，文中的有场证明单独给出。

关于非零场连通关联的指数衰减，见 Lebowitz 与 Penrose、Fröhlich 与 Rodriguez 的结果。本文给出的球外协方差总和估计从有限图上的配分函数恒等式另行推导。

Baxter 用最大遗漏本征值估计截断误差，Chan 讨论硬方块模型中角谱阶数与正确级数项数的关系。正文对有场 Ising 的全局两矩阵极值证明首项，并按同阶遗漏方向求和。实闭域上的投影与量词消去使用 Basu、Pollack 和 Roy 的定理。

Schur 递推是有界解析函数的经典方法。本文将其用于实系数正实部函数，给出同一组矩对磁化和压强的联合限制。

Baxter 的角转移矩阵论文提供角方程和级数方法的背景。本文所用的列映射值域条件和直和分类在正文中单独证明。

连续边界事件的概率与压强之间的联系可对照 Gamarnik 和 Katz 的局部边缘概率方法。Duchamps、Pitman 和 Tang 第四节回顾 Kaluza 的对数凸判据。本文用压缩算子的谱界直接证明更新系数非负并给出收敛半径下界。

体内与边界的协方差比较使用 Fortuin、Kasteleyn 和 Ginibre 的正关联不等式，以及 Lebowitz 所述的双副本方法证明的 GHS 三点不等式。正文在有限体积中给出所需版本的推导。

匹配矩与根点闭游走的关系见 Abért、Csikvári 和 Hubai 的定理 2.2。Butera 与 Pernici 表 I 用于核对正方格二聚体密度的前 24 项。行列式使用仓库的反演多项式，不依赖该文对负活度奇点的级数估计。

Baker 的工作提供有场铁磁 Ising 不等式的背景。Gauss、Radau 和 Lobatto 求积界见 Golub 与 Meurant。文中对余弦平方的分布给出两套求积界的直接证明，支撑上界由无零扇形另行证明。

低温下零点角度的展开见 Biskup、Borgs、Chayes 与 Kotecký 的式 (2.23) 和 (2.24)。该文[第 4 节的轮廓截断方法](https://arxiv.org/pdf/math-ph/0312041#page=28)是[复温度圆盘](paper/sections/wall_analytic.tex)的背景，数值界由本文推导。图的行列式公式见 Bass。文中给出反向边权互为倒数时的带权闭游走恒等式证明，再按轮廓周长控制系数余项。

[Jha 第 V 节式 (16)–(18)](https://arxiv.org/pdf/2504.18744v2#page=6) 已给出链积分核、反演和原子，允许带符号权重。该文的平方间隙为本文的 $1-u$。本文对共用概率测度给出正性成立及不成立的显式温区。对数矩下界使用 Lee–Yang 虚场解，公式见 [Matveev 和 Shrock 式 (2.23)](https://arxiv.org/pdf/hep-lat/9412105#page=6)。

有限图部分的双副本分解和删点比归纳可见 [Camia、Jiang 和 Newman 的勘误](https://arxiv.org/pdf/2611.09151#page=2)。该文在零场处对独立虚场展开。这里用同一场的 $x=1/\cosh^2 h$ 在饱和极限展开。[Watanabe 引理 12.9 和猜想 12.11](https://arxiv.org/pdf/2612.02542#page=135) 将单点系数与零点矩相联系，并研究覆盖之间的比较。本文的键导数证明处理固定图。

平面零场协方差的输入包括[对角 Toeplitz 公式](https://arxiv.org/pdf/1307.5913#page=3)、[Basor 与 Widom 式 (1)](https://arxiv.org/pdf/math/9909010#page=1) 及 [Aizenman–Higuchi 定理](https://arxiv.org/abs/1003.6034)给出的零场各相偶关联相同。文中直接证明了所需的[反射单调性](https://arxiv.org/pdf/1912.07973#page=23)。各维数指数衰减的背景可查 [Duminil-Copin、Goswami 和 Raoufi](https://arxiv.org/abs/1808.00439)。低温非解析性见 [Friedli 与 Velenik 第 3.10.9 节](https://www.unige.ch/~velenik/smbook/Statistical_Mechanics_of_Lattice_Systems.pdf#page=174)。

缩放零点使用 [Kotecký 和 Medveď 命题 2.1、定理 3.2 和式 (3.9)](https://www.cts.cuni.cz/~kotecky/publ/KM.pdf#page=7)中的实场极限。该文采用负边界。本文先翻转自旋并将场乘以逆温，再研究复场。取极限时固定缩放后的场。

临界磁化构造的实轴渐近输入见 [Camia、Jiang 与 Newman 定理 4](https://arxiv.org/pdf/1709.00582#page=4)。[Caselle 和 Hasenbusch 表 8](https://arxiv.org/pdf/hep-th/9911216#page=42)中的晶格预言只供数值比较。无序相的谱支撑论证用到 [Ott 推论 1.4](https://arxiv.org/pdf/1905.12928#page=5)。

方向逆关联长度的存在性和正性见 [Ott 定理 1.2](https://arxiv.org/pdf/1810.06869#page=2)。二重覆盖展开、实场比较和两种不同的系数问题见 [Watanabe 定理 4.2、6.9 及第 12 节](https://arxiv.org/pdf/2612.02542#page=135)。比值证明适用于二重覆盖的复合，单点推论有负圈限制。环面估计采用 [Ivashkevich、Izmailian 与 Hu 式 (3)–(5)](https://arxiv.org/pdf/cond-mat/0102470#page=3)，文内给出跨越临界点时的零频符号选择。

[Luo 与 Tian 式 (29)–(34)](https://arxiv.org/pdf/2611.08033#page=5) 给出偶数半周长的首段系数。倒序多项式的解析余项估计采用该文的[绝对团权上界 (47)](https://arxiv.org/pdf/2611.08033#page=7)。分方向系数恒等式在文内有有限证明。固定周长的多边形问题见 [Prellberg 与 Owczarek 推论 2.3](https://arxiv.org/pdf/cond-mat/9809156#page=6)。[Luo 与 Tian](https://arxiv.org/abs/2611.08033) 对固定外场各向同性模型的微分结论与本稿的独立耦合论证适用范围不同。

各向同性方格上的[液滴论证](https://arxiv.org/abs/2610.20569)及[固定非零场定理](https://arxiv.org/pdf/2611.08033#page=4)见 Luo 与 Tian。本文还考察混合求导后的联合关系。三维模型的线性化及次数比较可参照 Li、Li、Qi 与 Sun 的[第 2.4 节](https://arxiv.org/pdf/2612.02396#page=8)及[引理 3.7](https://arxiv.org/pdf/2612.02396#page=17)。实解析性用 [Ott 推论 1.4](https://arxiv.org/pdf/1905.12928#page=5)。正代数耦合的例子用 Lindemann 定理，参见 [Popescu 推论 3.2](https://arxiv.org/pdf/2306.14352#page=16)。

去掉度一顶点的广义环展开见 [Chertkov 与 Chernyak](https://arxiv.org/pdf/cond-mat/0601487#page=2)。多项式顶点权是 [Watanabe 与 Fukumizu 定理 3](https://arxiv.org/pdf/0808.1155#page=11) 的特例。间隙坐标中的零动量乘积特征向量见 [Fischbacher 与 Stolz 第 5 节及式 (5.48)](https://arxiv.org/pdf/1309.1858#page=19)。文中按所用归一化直接推导回返权。

[Jaekel 与 Maillard 第 2.2 节](https://www.lptmc.jussieu.fr/files/maillard/Inverse_jav16i9p1975.pdf#page=4) 已讨论各向异性有场正方格模型的转移矩阵反演。本文在一个方向冻结处按形式级数配对特征值分支。
