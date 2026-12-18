# Verification scope / 核验范围

Each published computation is accompanied by its input conventions, a command and an explicit
description of the comparison. Mathematical arguments, finite arithmetic and numerical evidence
have different scopes. Manuscript proofs are candidates for independent review.

## Manuscripts

Use Python 3.10 or later. Run these commands from the repository root. The TeX build uses
XeLaTeX and BibTeX with the LaTeX base, AMS packages, booktabs, geometry, graphicx, xcolor,
alphalph, etoolbox, fontspec and hyperref. Install TeX Gyre Termes and Heros plus Noto Serif CJK SC and Noto Sans
CJK SC, or the Windows fallbacks Times New Roman, Arial, SimSun, SimHei and Microsoft YaHei.

~~~sh
python scripts/build_paper.py
python scripts/check_editions.py
~~~

The build uses a fresh directory for each language and checks the final logs for unresolved
references, missing characters and overfull boxes. The second command compares all compiled
labels and bibliography identifiers and checks the source labels. Page numbers can differ.

## Arithmetic

~~~sh
python scripts/check_activity.py
python scripts/check_step.py
~~~

These standard-library commands recompute the results and compare them with the stored reports.
The larger check uses several million cached integer keys. The option `--write` replaces a report.

| Check | Observed result | Scope |
| --- | --- | --- |
| [Activity](output/checks/activity.json) | All 15,276 subsets up to size four on 25 unpinned sites were counted. The quotient agreed to order four. | At Y = 1/4, 9/25 and 81/100, split and unsplit recursions agreed with each other and with the pressure data through degree nine. |
| [Higher orders](output/checks/step.json) | At Y = 9/25 all coefficients agreed through order 13 over the rationals and order 17 modulo 1000003. | The implementation stored 129,806 and 5,906,821 moments respectively. Cache sizes depend on optimizations. The modular check does not determine the full integer. |
| [Inversion](output/checks/activity.json) | The residual vanished through degree 46 at the 93 integers from −46 to 46 and the three rational arguments above. | With the degree bound in the appendix this verifies the polynomial relation for the supplied tables. All 700 stored entries of B were nonnegative. |

The two tables originate in finite-strip calculations and a subsequent inversion.
[Pressure data](data/pressure46.json) are inputs to the full degree-46 identity check.
The tests above only derive the indicated lower orders independently from the lattice.
The [inverse data](data/inverse46.json) are checked by substitution into the equation of state.
The [reconstruction below](#polynomial-reconstruction) obtains both tables from local matrices.

## Corners and row compression

The following check requires NumPy, tested with version 1.26.4. Use ordinary Python without
optimization because some of the finite checks use assertions.

~~~sh
python scripts/check_corners.py
~~~

The [corner report](output/checks/corners.json) records these comparisons.

- All supported paths and their layer marginals passed at side lengths 1 through 8. The same
  sizes gave 510 modular pivot comparisons at q = 3/5. Direct enumeration at X = 2/7
  agreed with the diagonal recursion at sides 1 through 4.
- At (q, X) = (3/5, 4/9) and (5/13, 49/64), the row factorization and the diagonal
  recursion agreed through side 5. For each pair, 12 glued graphs with up to 16 sites
  were enumerated, comparing the partition sum and the marked spin numerator.
- At Y = 9/25, the weighted four-by-four rectangle in the appendix was compared with
  enumeration of all 65,536 configurations. The corrected contractions matched through
  degrees 3, 5, 7 and 9. With modulus 1000003, t = 8 and 12 gave pressure coefficients through
  orders 15 and 23 with largest retained dimensions 3 and 5. These ranks refer to these runs.

## Rational witnesses for real fields

~~~sh
python scripts/test_rows.py -v
python scripts/check_transfer.py
~~~

All ten small tests passed, including dense row powers, direct trace comparisons, interval
containment and rejection of a poor trial vector. The small Perron reference uses floating
point diagonalization and is a consistency check. The [seven certificates](output/checks/transfer.json)
were generated and then verified in a separate invocation from the saved [integer arrays](data/transfer).
The checker requires NumPy, loads the compressed JSON without pickle and rejects invalid
shapes or nonintegral tensors. Each array is accompanied by its own positive denominator.
The checker recalculates residuals, the error of arithmetic, the finite-size correction
and outward decimal bounds. It compares all entries and the SHA-256 of the witness with
the stored report. The underlying hypotheses are in the [row section](paper/sections/rows.tex).

Use `python scripts/check_transfer.py --case 7` to check the narrowest pressure interval.
The optional `--generate` replaces all seven files and the report with new numerical proposals.
It is unnecessary for checking the published witnesses. Their layout is an ordered list
of candidate chains for width L and then L+1. Within a chain the arrays have indices
(left bond, upper bit, lower bit, right bond), with lower dimension one for a vector.
Every displayed bound refers to the stored data. A different SVD library may return
different witnesses.

## Two-matrix certificates

~~~sh
python scripts/check_transfer.py --case 5
python scripts/check_transfer.py --case 7
python scripts/check_local.py
~~~

Run the first two checks to verify the strip upper endpoints used by the third.
The [local report](output/checks/local.json) uses all seven [small trials](data/corner_trials.json)
and five [larger trials](data/corner_magnetic_trials.json). The local checker itself uses the
Python standard library. It checks positive definiteness by rational elimination and evaluates
an explicit trial vector. It then applies the quadratic bounds using the upper endpoints in
the strip report. All twelve comparisons passed, including compatibility with the direct
magnetization intervals. The inequalities and rounding rules are in the
[certificate appendix](paper/appendices/transfer.tex).

For an independent proposal run, `python scripts/propose_local.py` uses NumPy to construct
new pairs from strips of width 39 and 77. It writes only in the ignored build directory.
All twelve newly generated lower bounds were also checked by the rational verifier.
Some final digits differed from the stored trials. The printed enclosures in the manuscript
refer to the published arrays. Neither the proposal nor its verifier proves global optimality.

## Rank bounds, constructions and rational arithmetic

```sh
python scripts/test_corner_gap.py -v
python scripts/test_corner_rational.py -v
python scripts/corner_construct.py
python scripts/corner_rational.py
```

All eight small tests in the first file passed. They cover the spin interval,
an independent-spin curve, strict extension, mixed products, factorization with
a singular bottom, the positive matrix comparison, folding and conditional
column selection. Some tests use floating point. In the width 47 example
the weighted mean was 13423.31708364682 and the selected column attained
13423.317083686998. This is a floating-point demonstration.

All four tests in the second file passed. They check exact orthogonality,
compare lost weight with floating-point diagonalization on three examples,
compare a sweep with a dense row, and check the parameter inequalities at
3, 15 and 64 bits. For q = 3/5 the direct rational solver ran at X = 10⁻⁵
and 10⁻⁹ for 8 and 20 bits respectively. Each interval contained its
independently calculated width-five strip enclosure and met the width target.
The small illustrative run at X = 1/4 used 96, 102 and 106 rational rotations
on its three sweeps. The final printing in this example rounds to floats.
These small tests do not establish a complexity bound or demonstrate the
practicality of the conservative schedule at weak field.

## Return operators and covariance

```sh
python scripts/test_agler.py -v
python scripts/check_returns.py
```

The four tests passed. Permutation encoding was inverted for one to six labels.
Coefficients from both recursions agree with spin enumeration on an isolated
vertex, a triangle, a triangle with a parallel edge, a four-cycle and the
complete graph on four vertices, with uniform and inhomogeneous weights.
For the polynomial kernel, covariance and uniform-field tail test we also
used a five-vertex graph with root degree four. These checks use fractions.

The [return report](output/checks/returns.json) compares two exact recursions
at q = 3/5 against the pressure table. The walk through degree five and
the pinned sets through degree ten can also be run separately using
`python scripts/agler_walk.py --n 5` and `python scripts/agler_sets.py --n 10`.
For a different check, the report constructs dense return matrices of orders
1, 2, 7, 11 and 73 on five small graphs. The excess of the largest singular
value over one, the norms of the first ten cyclic defects and the error
against direct enumeration at complex activities are below 10⁻¹². This
part uses floating point. Passing `--write` to the report script replaces
the file and is unnecessary for replay.

## Shifted cuts and strong-field series

```sh
python scripts/test_corner_equivalence.py -v
python scripts/check_series.py --quick
python scripts/check_series.py
```

The four finite comparison tests passed. Mixed seams were checked with exact
Taylor coefficients for n = 1, 2, 3. The other checks use NumPy floating point.
They include the reflected row identity at widths 2 through 8 in steps of two,
plus-boundary iteration and periodic power traces at widths 1 through 6,
and mixed overlaps of five trials, including singular and complex cases.

The [series report](output/checks/series.json) was generated by the full
calculation. The quick option replays the scalar tests and four short cases.
The full run checks the scalar case at three couplings. At q = 3/5, it checks
11 ordinary coefficients over the rationals and 46 modulo 1000003. The
residue 769352 at order 47 for the logarithmic derivative is outside the
pressure table. The product-column check below reproduces it separately.
The local update reads no stored coefficients. Comparison uses the reference
table after the solve. The squared environment checks the leading
logarithmic derivative deficit at orders 2, 4, 12, 16, 20 and 24 exactly,
and at 32, 40 and 44 modulo 1000003, together with all lower orders.
Order two has zero deficit. A modular comparison cannot certify the full
rational polynomial. The report records the actual retained orders.

For individual replays and the optional high-precision experiment use

```sh
python scripts/corner_series.py --t 24 --prime 1000003 --check
python scripts/corner_series.py --t 8 --leading --check
python scripts/corner_leading.py --max-D 8 --x 1/10000
```

The last command additionally requires mpmath (tested with 1.3.0). The
ratio of estimated trial error to the predicted leading term at q = 3/5
ranged from 0.999006976055023 to 1.00097599503544 for dimensions one
through eight. These are approximate trials against a degree 46 series,
without a certificate of global optimality.

## Products of local matrices and moment bounds

```sh
python scripts/check_words.py --quick
python scripts/test_corner_words.py -v
python scripts/check_words.py
python scripts/corner_values.py --x 1/2
python scripts/corner_values.py --x 9/10 --terms 540
python scripts/corner_values.py --q 3/5 --k 5 --x 1/2
```

The quick check uses the standard library to verify the primes, modulus,
coefficient bounds, denominators and congruences of the
[saved table](data/corner_words47.json). It checks orders 1 through 46 at
q = 1/2 against the pressure polynomials and reproduces the
[two endpoint calculations](output/checks/moments.json).
The full check also recomputes all ten prime-field runs with NumPy, including
their intermediate ranks and stopping depths. Nine primes suffice for the
centered integer lift. The product has 210 bits. The tenth agrees.
All 47 rational coefficients at this coupling were therefore regenerated.
A separate run at q = 3/5 agrees with the environment algorithm through
degree 47 modulo 1000003. The methods share the local enlargement and
series arithmetic. Neither check reconstructs the full polynomial in q.

To rebuild the table under another name use
`python scripts/corner_words.py --q 1/2 --k 12 --crt --check --save recomputed.json`
and `python scripts/corner_values.py --file recomputed.json --x 1/2`.
The saved field data use primes below ten million. The observed maximum
retained rank of 15 bounds each product's inner dimension by 30 before
compression. A sum of 30 products of reduced residues fits in signed
64-bit arithmetic. The implementation reduces between coefficient updates.

Six additional tests passed, including rational and finite-field agreement
on small inputs, rejection of an altered extra-prime residue, a terminating
Schur example, spin reversal, and comparison with finite expressions on
three tori at sizes 5 and 7. Those last comparisons test interval inclusion
only. The proof of the moment bounds uses no torus estimates from the
comparison script. At q = 3/5 and X = 1/2 the two intervals from 19 moments
contain the corresponding strip enclosures at widths 85 and 86, rank 6,
25 iterations, short cycle 6 and 1460 bits of contraction precision.

## Half rows and compact equations

~~~sh
python scripts/test_corner_fixed.py -v
~~~

Six tests passed. At q = 3/5 the rational tests cover the even and odd
rotation identities at X = 7/13 and heights 1 to 3, the center traces at
X = 9/10 and heights 1 and 2, and the open ends on a periodic row at
X = 5/8 for lengths 2 to 4 and 1 to 3 added rows. The last test compares
the two finite contractions before introducing the infinite isomorphism.
The two series tests check the first missing term at cutoffs 2 and 6
over the rationals, and at a tied order 32 modulo 1000003.

The square residuals and scalar stationary point are floating-point
illustrations. At q = 3/5 and X = 9/10 the scalar gives pressure
0.7644097263746064 with maximum residual below 2e-16 in this run.
The [rational trials](paper/appendices/transfer.tex) give a lower bound
above 0.76827655. The [counterexample](paper/sections/cubic.tex)
proves strict inequality analytically for all interior parameters.
No finite test can establish the dense range condition in the limit.

## Scalar recursion and kernels

~~~sh
python scripts/test_corner_scalar.py -v
python scripts/corner_scalar.py --q 3/5 --order 7 --check
python scripts/corner_scalar.py --q 3/5 --order 10 --prime 1000003 --check
~~~

All six tests passed. These include the sector step from sizes one and
two at X = 7/15, direct enumeration and series division for all words
of length at most three through degree three, and invariance under extra
padding for selected words. A three-atom synthetic measure checks the
double-integral identity in the error ratio argument. It supplies no
information on the actual subleading spectral edge of the model.

The two runs reproduced all seven rational and ten modular coefficients
at q = 3/5. They generate the coefficients before reading the pressure
table. The final modular residue of 10 times the tenth coefficient is
981082. The calculation caches subset sums, so its memory cost grows
rapidly with the order. The [appendix](paper/appendices/series.tex)
derives the operations. The entrywise kernels are available through
`Angular(Y).kernels(n, w, v)`, with Y = q² a rational number,
n the order and w and v ordinary strings of zeros and ones.

## Runs of plus spins

~~~sh
python scripts/check_boundary.py --quick
python scripts/test_boundary.py -v
python scripts/check_boundary.py
~~~

At q = 1/2 the full check regenerated all five fields of the
[saved ratios](data/corner_boundary23.json) including the dimensions at
each step. Four primes with a 94-bit product lift the coefficients and
one more checks them. The final dimension in all fields is 15. All 24
ratios through degree 23 matched the original data. The quick check
skips generating the residues. Both modes check the lift, renewal
identity, predicted leading terms, positive root substitution as a
formal series, the pressure comparison through degree 23 and all
[reported enclosures](output/checks/boundary.json).

Six tests passed. These include low-order comparison with the angular
recursion, exact enumeration of interval covers up to length five,
rejection of changed residues and numerators, and the case when
rounding reduces the lower bound on the atom weight to zero. At
X = 1/4, 1/2, 9/10 the two pressure intervals from boundary runs
contain the interval computed using 47 moments at the same coupling.
The pinned strip check uses floating point and widths two to five at
three parameter pairs. The proof of isolation in the infinite limit
is in the [manuscript](paper/sections/runs.tex).

**Correction.** The previous leading-order test required exact equality
of real and modular orders. At q = 1/10 modulo 29 the two contributions
to the sixth-degree term of the fourth renewal coefficient cancel.
The verifier checks the residue of that coefficient and absence of
earlier terms. The seventh-degree residue is nine. The test compares
all computed entries through degree seven with rational reduction.
The [worked example](paper/appendices/runs.tex) shows the cancellation.

To reproduce one enclosure use `python scripts/corner_root.py --x 9/10`.
For a fresh file use
`python scripts/corner_boundary.py --q 1/2 --k 12 --check --save recomputed23.json`.

## Covariance loss and the shifted series

~~~sh
python scripts/test_bulk.py -v
~~~

Four exact checks passed. On a 4 by 3 plus-boundary rectangle at
q = 3/5 and X = 5/8 the script enumerates 4096 configurations. It tests
covariance composition for all distinct triples under four pin sets,
the adjacent-pair lower bound, and both losses from pinning the two
interior sites of a four-site row. The finite endpoint marginals are
computed separately. A synthetic three-atom example checks the shifted
series identity through order 12 for shifts 0, 1 and 5. The infinite
support, summability and exact radius claims rely on the proofs.

## Exact-moment bounds and polynomial reweighting

~~~sh
python scripts/corner_filter.py
python scripts/test_filter.py -v
~~~

The [degree report](output/checks/filters.json) reproduced the sufficient
shifts 31, 211 and 6824 and polynomial degrees 18, 51 and 493 for q = 1/2
and X = 1/2, 9/10 and 99/100. It also checked eight exact rational
bisections against a measure with an atom at 8/9 and a uniform component.
The four additional tests cover the polynomial identity, the reweighted
moments, interpolation at four rational nodes and rejection of a singular
matrix pair. In the interpolation example the moments match through
degree four and the predicted discrepancy at degree five holds exactly.
The error bounds for 23 exact Ising moments are conditional. The saved
degree-23 Taylor data alone cannot certify this accuracy.

## Weak fields and susceptibility

```sh
python scripts/pressure_inverse.py --check
python scripts/test_inverse.py -v
python scripts/check_inverse.py
```

The standard library suffices. The first command transforms the pressure table
and checks all 700 inverse entries. Direct evaluation and reversion also agree
through degree 46 at Y = 1/4, 9/25 and 81/100. All seven tests passed, covering
reversion against the order-47 moment data at q = 1/2, comparison with the
Schur intervals, signed interval powers, zero-field bounds, the Bernstein
upper bound, weak-field refinement and susceptibility. The
[report](output/checks/inverse.json) records four enclosures rounded outward
and 47 calculated coefficients. The external reference is limited to orders
0–26 of the [OEIS main entry](CITATIONS.md). Its checksum uses SHA-256 on
the decimal integers joined by commas with no spaces or terminal newline.
The degree-46 partial sum at t = 1/19 and the enclosure use shared input.

## Polynomial reconstruction

All the commands in this section require NumPy. No optimized Python mode is used.

```sh
python scripts/test_polynomials.py -v
python scripts/inverse_generate.py --n 13 --check --q 3/5 --y 1/3
python scripts/rebuild_polynomials.py --replay data/word46.json --check
```

The rectangle sweep at degree 13 used four primes, each with seven nodes,
and reached dimension three. At degree seven, three primes, three nodes and
dimension two sufficed. All four tests passed, including the order-five
comparison with reference reads disabled, direct enumeration at a large
prime and rejection of a modified check residue. For a complete fresh
calculation run the following command without a cache. The worker count
can be reduced.

```sh
python scripts/rebuild_polynomials.py --order 46 --workers 4 --save build/word46.json --check
```

For resumption one can add `--cache build/jobs`. Use an empty directory for
a fresh run. The two target files are read only at the final comparison.

The complete run started with **zero cached samples**. The
[certificate](data/word46.json) contains 462 modular evaluations,
33 nodes in each of 14 fields. The 303-bit product of 13 primes exceeded
twice the proved coefficient bound. Prime 9999823 was held out and checked
all coefficients. All 24 dimensions per evaluation were 2, 4, 8, 13, 14
and then 15 at every remaining update. The 700 entries of the inverse
table agree. Integer reversion followed by interpolation recovered all
2208 entries of the pressure table, including the zero coefficients.
These are two outputs of one reconstruction from the lattice.
Replaying saved residues checks the lifting and polynomial arithmetic
without repeating the local matrix updates. The SHA-256 of the shipped
certificate is `f722780283f56f6f9f8604cffd06050661aca80892513e2d6a3959c56baaa213`.

## Algebraic approximations at criticality

```sh
python scripts/check_critical.py --exact-only
python scripts/test_critical.py -v
python scripts/check_critical.py
```

The first command requires the standard library only. The remaining commands
also use mpmath (tested with 1.3.0). The [report](output/checks/critical.json)
keeps rational certificates separate from the 75-digit working precision
of the numerical evaluations. With 46 terms and Taylor degree eight, the
four lower bounds for the ratio of the entire added tail to the leading
binomial are greater than 0.2423. Two exact solvers agree on the two-mode
multipliers. Integer fifteenth-root comparisons enclose the limiting amplitude
of each model. The four intervals are disjoint. The error relative to the
physical magnetization at order 46 is unknown.

All three tests passed, including the derivative comparison, coefficient
matching, checks on the four moment matrices and a small-field comparison
to each approximation's own limiting amplitude. The floating report includes
24 evaluations and four comparisons to a two-power extrapolation.
The two-mode deviation at field 1e-72 is about 4.33e-15. The three-mode
formula passes a tolerance of 1e-22 against its own limit there.

## Noncritical field intervals

```sh
python scripts/check_phases.py
python scripts/test_phases.py -v
```

The [uniform estimates](output/checks/phases.json) use rational arithmetic
for the ten couplings, including all admissible cuts on the denominator-100
grid. The two free squares use radii four and five. The reported errors
are upper bounds with the true quantity as denominator. At q = 1/2,
the bound for magnetization exceeds two. The field is unrestricted except
that it must be real and nonzero. The table makes no uniformity assertion
in temperature.

Five tests passed. These include enumeration of all 512 configurations
of the 3 by 3 free square at three couplings and an endpoint test at
q = 9/10. At q = 21/50 a radius-one square fails to yield an upper bound,
as detected by the program. The tests also check agreement with direct
inversion at twelve parameter pairs, construction from the degree-five
sweep with no table reads, and the two extreme cuts at both
y = 2^(-130) and y = 1 − 2^(-90). The uniform calculation and the
square transfer use the standard library. The separate sweep test needs NumPy.

## First imaginary-field zero

```sh
python scripts/test_matching.py -v
python scripts/check_matching.py
```

All four tests passed. The tests compare tensor and spin formulas at
t = 2/7 and tensor and matching formulas at zero on all 64 labeled simple
graphs on four vertices. They also compare two more positive parameters
on three graphs, reverse the vertex order, test all 32 changes from zero
on the four-cycle with parameters in {0, 1/60}, and exercise a double root.
The [rational report](output/checks/matching.json) covers five graphs.
Its 26 changes give 20 strictly separated pairs of largest roots and
six identical polynomials. A rational upper bound on the arctangent
verifies the angular comparison in each case. The finite checks require
only the standard library.

## Matching moments and path memory

```sh
python scripts/test_walks.py -v
python scripts/check_walks.py
python scripts/walk_gap.py --verify data/walk_gap.json
```

All four tests passed. Local path enumeration agreed through order 9 for
both columns. Rational moments from the pressure and inverse tables agreed
through order 46 at q = 1/20, 1/2 and 9/10. A separate extraction from
[Table I of arXiv:1206.0872v1](https://arxiv.org/pdf/1206.0872#page=4) with
`pdftotext -layout -f 4 -l 4` gave 24/24 matches for the signed half-moments
of the matching limit. The script repeats the digest check offline, using
comma-separated signed decimal integers without spaces or a trailing newline.
The external comparison ends at order 24.

The [report](output/checks/walks.json) includes the negative 976-digit
determinant. Increasing the comparison value by one unit in its last place
makes the finite test positive definite. The true upper bound instead uses
[6314 state weights](data/walk_gap.json). The verifier recomputed these
types and 248 types at each of seven positive couplings. All denominators,
signs and outward comparisons passed using rational arithmetic.
An optional search with NumPy, `python scripts/walk_gap.py --save build/walk_gap.json`,
reproduced the saved bytes here. Other floating-point builds may return
different witnesses. Use the rational verifier on any replacement.

## Spectral quadrature

```sh
python scripts/test_spectrum.py -v
python scripts/check_spectrum.py
python scripts/positive_spectrum.py --q 1/2 --y 1/2 --places 35
```

Six tests passed. For a 25-atom distribution, both parity rules bracketed
the known transform at four arguments for orders 1 through 16. A separate
four-atom calculation compared integrated bounds against direct logarithms.
Other tests exercised singular data, endpoint restrictions, table-free order
5, monotonicity of the width, and intersections with the inverse and Schur
enclosures. The program checks interiority before using the physical data.
A user-supplied support bound needs independent justification.

The [order-46 report](output/checks/spectrum.json) was regenerated and
checked. Its seven uniform widths refer to the exact rules before integration
rounding. For q = y = 1/2 the computed pressure enclosure has width below
1.88e-30 after intersection. At q = 9/10 the susceptibility is bracketed
between consecutive decimal grid points of spacing 1e-36. For q at most 1/2
the degree-only comparison uses the full support and has no finite uniform
width by this test.

## Low-temperature contours

```sh
python scripts/test_contours.py -v
python scripts/check_contours.py
python scripts/contour_tail.py --verify data/contour_tail.json
python scripts/contour_response.py --q 1/5 --y 999999/1000000
```

Six tests passed. Direct closed-walk enumeration agreed through length 12.
A separate test enumerated all 512 spin configurations on a three by three
box, including a nested square and degree-four contacts. The spin and
contour product sums agreed for three cutoff and weight choices. The tests
also reject invalid radii and compare response intervals to the inverse
method at three temperatures and two positive fields.

The [report](output/checks/contours.json) records area digests through length
96, the decay test at 5/16, three large-perimeter bounds, four weighted
tails per temperature, relative errors and a pointwise example. All 141
[radii](data/contour_tail.json) passed. Verification uses the standard
library, including an integer search for the fractional power ceiling.
An optional NumPy run of `python scripts/contour_tail.py --save build/contour_tail.json`
recovered the saved bytes here. Only the pointwise evaluation uses the
pressure table. Zero field in this section means the right limit.

## Four strips and the chain measure

```sh
python scripts/test_chains.py -v
python scripts/check_chains.py
python scripts/strip_shanks.py 17 build/fresh36.json --through 36 --compare data/pressure46.json
python scripts/chain_exclusion.py --full
python scripts/chain_log.py
```

All six tests passed. These include spin sums for short strips of both parities,
small instances of the four-strip formula, and separate checks of the angular
and logarithmic polynomials. The strip calculation reproduced 1,368 coefficient
positions through degree 36. The [report](output/checks/chains.json)
compares the contour estimates for degrees 13, 36 and 46, records the order-six
negative determinant and the signs and root brackets for orders 7, 16 and 24,
and gives the rational polynomial used in the logarithmic test. The degree-13
computation starts from rectangles. The higher orders use the two
[coefficient tables](data). Run the strip command for the separate degree-36
reconstruction. The logarithmic bounds passed on 64 intervals. To repeat
the optional search for the 47 short-contour radii at q = 1/5, run
`python scripts/check_chains.py --write` with NumPy and compare the report.

## Endpoint fitting and the majority probabilities

```sh
python scripts/test_majority.py -v
python scripts/check_majority.py
python scripts/chain_anchor.py --q 1/5 --y 999999/1000000
python scripts/response_positive.py
python scripts/majority.py --q 1/2 --y 2/3 -n 46
```

The seven tests passed. Direct spin sums on five finite graphs at two
fields matched both marked-component identities and the edge deletion
formula. The graphs include parallel edges, a zero coupling and isolated
sites. A separate bond expansion tested all site pairs, edge derivatives,
vertex deletions and log ratios through order six. Other tests cover the
integrated monomials, binomial majorities, temperature ordering, interval
overlaps and rejection of a bad witness.

The [report](output/checks/majority.json) records the three endpoint-fitted
bounds, the 1,081 positive integers of the finite response check and the
pressure and magnetization intervals at six temperatures. Direct binomial
summation and factored polynomial multiplication give identical coefficients.
The 276 finite masses from the pressure and inverse tables match exactly.
The [248-entry vector](data/response_gap.json) yields a squared sine gap
above 0.010935 at q = 29/50 by rational arithmetic. Only regeneration
with `python scripts/response_positive.py --search` needs NumPy.
The finite tests are independent checks on formulas in the all-order proof.

## Plus boundary and the scaled field

Run `python scripts/test_pinning.py -v`. All four tests passed.
For each of q = 1/4 and 3/5, exact sums on all nested pairs of subsets of
a two-by-three rectangle gave nonnegative marked numerator coefficients
in 1,458 cases with a specified site. A separate two-by-two calculation
checked the one-site conditioning identity with heterogeneous applied fields.
The spin reversal test counted crossing bonds for every configuration on
squares of sides one through three. For q = 1/4 and 1/2 on the same sizes,
the cumulant exponential and every marked-site product agreed through
degree ten with independently formed spin sums. An initial implementation
converted an integer zero to floating point during factorial division.
The test now divides in the rationals and checks the coefficient types.

The estimates for growing volumes and the location of the limiting zeros
are analytic arguments. The finite tests check identities in those arguments.
The [real-field surface limit](CITATIONS.md) is an external theorem.

## Field filters and critical curves

```sh
python scripts/test_field_series.py
python scripts/check_field_series.py
python scripts/field_filter.py --fresh --q 3/5 --n 6 --m 3 --radius 3
python scripts/critical_series.py --n 46 --modes 6 --field 0.01
```

All four tests passed. The direct binomial sums and the recurrence agree,
including a fresh order-six reconstruction at two couplings. Exact checks
cover the coefficient and difference formulas. At 100 decimal digits the
47 inverse moments, the pressure sum and six digamma differences fall in
their independently computed rational intervals. Differentiating each
critical pressure and magnetization at four fields gave the stated
derivatives within the test tolerance of 1e-65 times the larger of one
and the absolute target.

The [report](output/checks/field_series.json) records the two sufficient
orders for 32 bits, the exact rational intervals from three eliminations,
and separate numerical comparisons at orders 16, 32 and 46. The sufficient
orders were calculated without constructing polynomials at those orders.
The 46th-order sign proof checks 46, 44 and 42 prefix inequalities and a
single strict lower bound per tail. The amplitude intervals apply to the
three approximants.

## Bernstein probabilities, covariances and covers

```sh
python scripts/test_response_laws.py
python scripts/check_response_laws.py
python scripts/bernstein_law.py --fresh --n 6
python scripts/torus_error.py --L 5 --q 4/5 --X 9/10
```

The 15 tests passed. The polynomial checks include 144 two-copy identities.
The nonzero counts for the site response, covariance, bond disagreement
times two and the bond derivatives are 104, 111, 86 and 257 for the
triangle at degree four, and 221, 158, 179 and 692 for the four-cycle
at degree three. The calculation uses the variable x/4 and independent
bond parameters. A fresh sweep also gave the first six nonconstant rows.

The [integer table](data/bernstein46.json) stores one list per n starting
at zero. Divide entry r by the product of the central binomial coefficient
at 2n and the binomial coefficient at (4n,r) to get the probability.
Both transforms from the related pressure and inverse tables matched all
4,371 entries. The [report](output/checks/response_laws.json) checks
onsite and nearest-neighbor factors and susceptibility through order 46
at four q values. For each q, direct enumeration of supports of at most
four minus spins on the eight by eight torus checked six displacements
at order four, using translations to fix one of the minus spins.

Twisted cycles of lengths 3, 4 and 5 passed through degree 30. For two
triangles linked by a single edge the same finite check passed. The rooted
theorem for this last example covers only degrees below six. Tests at
higher degrees leave the general rooted comparison open.

The zero-field product with the parity change was compared numerically
with exact traces for four q values and four sizes at 80 decimal digits.
Each relative discrepancy was below 1e-65. An additional direct spin sum
checked the three by three torus at two nonzero fields. For the two size-five
examples the program bounds the Onsager series with at most 8,192 terms,
bisects roots to 84 binary places, and rounds the final intervals outwards.
In both examples the two methods give intersecting plane enclosures.
The finite-graph checks alone would not imply such enclosures.

## Local recursions and independent dilution

```sh
python scripts/test_local_growth.py
python scripts/check_local_growth.py
python scripts/local_growth.py --q 1/2 --n 7 --check
python scripts/local_table.py --n 6 --check
python scripts/defect_evolution.py
```

All 13 tests passed. The [local report](output/checks/local_growth.json)
is generated by computing the local series and Newton table before opening
the stored transforms. The seven-order site and bond calculation at q = 1/2
visited 1,573 site states, 6,070 bond states and 133,161 component terms.
The six-order table agreed in all 91 entries. For the independent variable
u = 1 − tanh h, the script reversed the edge deletion order and checked
five orders at q = 2/5. Direct sums checked 104 derivatives on three graphs
at four values of u, including saturation. The reported bounds at t = 99/100
assume exact integration. The nested integrals were not evaluated numerically.

The triangle test enumerated all independent environments for one, two and
three trials per bond at two sets of means and two fields. It compared the
site coefficients through order ten, the real-field substitution and the
normalized log error. A separate enumeration of 32 spin configurations on
a forest verified the negative sixth coefficient in the failed triangle
inequality for pair disagreements.

## Temperature and component estimates

```sh
python scripts/test_thermal.py
```

All four tests passed. They check the rounded constants by integer powers,
the critical index in every stored nonconstant row and the order-46
scaled entry by taking thirtieth powers. The positive series estimate is
checked at five rational values through order 46. At two couplings on a
three by three torus, the field comparison for the component weight was
checked at t = 1/4 and 3/4 on every rooted connected set of at most three
sites. This gives 19 sets per coupling. The field-independent factor cancels
and raising to the ninth power removes the pressure root.

The finite checks do not establish any of the
[additional scaling or specific heat assumptions](DEPENDENCIES.md).

## Majority bounds, polynomial approximation and joint response region

~~~sh
python scripts/test_eval_local.py
python scripts/test_spectral_region.py
python scripts/check_field_bounds.py
python scripts/eval_local.py --K 0.44 --H -0.001 --n 4
python scripts/eval_local.py --q 1/2 --X 1/64 --n 5
~~~

The 14 evaluator tests and three region tests passed. The evaluator generates its own
moments by local recursion. Its array `d` is the sequence of majority tail probabilities.
The [comparison report](output/checks/field_bounds.json) uses the stored order-46 pressure
table. The five order-five intervals contained the corresponding order-46 estimates for
all three observables. Both endpoints of the joint region's magnetization projection
agreed exactly with the quadrature values for three parameter pairs and nine orders.
At the critical point four certified lower bounds on pressure widths in the majority
class exceeded the widths of the corresponding polynomial enclosures with spectral
positivity. The two comparisons use different admissible classes. See the
[arithmetic details](paper/appendices/fields.tex).

## Independent horizontal and vertical couplings

~~~sh
python scripts/check_directional.py
python scripts/test_rod_field.py
python scripts/rod_field.py --n 5
python scripts/rod_resum.py --n 5
python scripts/rod_root.py --n 5
python scripts/rod_root.py --X 1/65536 --n 4 --general
~~~

The [directional report](output/checks/directional.json) uses NumPy 1.26.4 and
SymPy 1.14.0 in the tested environment. Rectangles produced 88 nonzero entries
`[a,b,d,coefficient]` at total orders 2 to 10. Grouping them by total order and
third index reproduced the isotropic polynomials. Three two-way sweeps matched
rectangle expansion, including order 23 at u = 3 and v = 7 modulo 1000003.
The last coefficient was 30025 and the largest retained dimension was five.
All four rational functions agreed symbolically. The fourth numerator was
checked for coprimality with the displayed denominator.

The three evaluators themselves require only the standard library. All eight
field tests passed, including a decoupled chain identity, spectral and
inverse-table comparisons, checks of both root search options, two printed
boxes and a weak-field overlap test. In weak fields the guaranteed intervals
can be wide. See the [bounds](paper/appendices/directional.tex).

## Pole multipliers and high-area coefficients

~~~sh
python scripts/test_rod_coefficients.py
python scripts/check_high_area.py
~~~

All seven tests passed. The [high-area report](output/checks/high_area.json) checks
36 pole multipliers by nested subset sums. Two coefficient formulas and interval
shape counting agreed on 324 inverse coefficients. The pressure formula matched
792 single-shape counts. Direct logarithmic rectangle interpolation through area
11 gave 55 comparisons, including 15 at the first two-return boundary. Summation
over directions and the formula with theta series agreed at 274 positions. The
stored tables permitted 90 pressure and 76 inverse comparisons. Only the leading
two inverse coefficients were evaluated at order 10000. See the
[finite calculations](paper/appendices/high_area.tex) and [external inputs](CITATIONS.md).

### Directional poles

~~~sh
python scripts/test_axis_poles.py
python scripts/check_axis_poles.py
~~~

Five tests passed. The [report](output/checks/axis_poles.json) reproduced
143 ordinary leading coefficients modulo 65521 and 21 exceptional ones
modulo 1000003. All agreed with interpolation and were nonzero. At the
additional specialization X = 5 modulo 1000003, the reduced denominator
degrees through order eleven were 1, 4, 8, 14, 23, 34, 50, 71, 98, 131
and 174. Specialization alone cannot certify the symbolic denominator.
The strip implementation uses NumPy (tested with 1.26.4) and signed 64-bit
arrays. Its stated input range is orders 1 to 14, prime modulus greater
than twice the order and at most 2000003. The interpolation also needs
enough distinct regular points.

### Integer reconstruction and finite-length calculations

~~~sh
python scripts/axis_recurrence.py --n 8 --check
python scripts/test_axis_recurrence.py
python scripts/axis_table.py --check
python scripts/axis_sweep.py --n 8 --prime 65521
python scripts/axis_sweep.py --n 6 --correct
python scripts/axis_field.py --n 3 --check
python scripts/axis_field.py --n 4 --X 1/16 --Y 1/16 --Z 1/9 --check
~~~

The first command regenerates the [eight directional rows](data/axis8.json)
and compares both that table and the [six-row prefix](data/axis6.json).
Use `--save build/my-axis.json` after creating the build directory to keep
a separate copy. Each term is an exponent pair followed by the signed integer
coefficient. The numerator represents the directional pressure coefficient
multiplied by its order and denominator. Row eight uses eleven primes and
has bidegree (171,71). The exact height bound has 203 bits and the product
of primes 220 bits.

Twelve tests passed, including the inversion polynomial, rational values,
a direct check through vertical count 80 at horizontal count eight, and
the independent rectangular calculation of all 380 possible positive-area
positions for half-perimeters 2 to 17. The [isotropic table](data/axis17.json)
gives coefficients of the logarithmic field-activity derivative. Of those
380 entries, 323 agree with the area-46 data and 57 are beyond that table.
The 133 comparisons with the high-area formula overlap this count.

The sweeps agreed with the strip method. The maximum observed sizes were
16 at length 121 and 5 at length 57 at their respective orders. In the two
field examples the marked and strip calculations gave identical rational
endpoints for all three observables. Both share the final change of variable
and error bounds. The stored order eight alone gives no guarantee of small
relative error at a weak field.

### Loop expansion, returns and two interval calculations

~~~sh
python scripts/loop_core.py --check
python scripts/test_loop_core.py
python scripts/check_loop.py
python scripts/loop_field.py
python scripts/loop_disk.py
~~~

Run these commands with assertions enabled. The first regenerated all eight
nontrivial rows of [the table](data/loop9.json) from the two strip transfers,
including the denominators and seven lifting primes. The 140-bit prime product exceeds
twice the conservative 120-bit coefficient bound. The order-nine numerator has 258 terms. A separate particle calculation
checked 60 leading multipliers at primitive roots modulo 65521.

Seven tests passed, including a direct sum over the 512 spin states of a
three-by-three torus, exchange of the two directions through degree nine,
and field intervals. The [machine-readable report](output/checks/loop.json)
checks inclusion of the order-16 spectral intervals in both order-nine loop
intervals at three isotropic points. It records pressure and magnetization
widths at a high-temperature weak field and an example whose pressure
error bound exceeds 175306. The latter is an upper estimate on error and
does not establish a large actual error. The disk exclusion uses a lower
bound on the square roots in the radius denominator. Endpoints are printed
with outward rounding. See the [arithmetic appendix](paper/appendices/loop.tex).

### Comparing coordinates, numerator counts and the loop sweep

~~~sh
python scripts/test_loop_sweep.py
python scripts/loop_bridge.py
python scripts/numerator_freedom.py
python scripts/loop_sweep.py --n 7
~~~

Four tests passed. At five regular parameters modulo 1000003, the two
substitutions agreed on all 450 positions through degrees eight and nine
in the physical vertex variable and the rescaled vertical variable.
An explicit orbit enumeration reproduced the three dimension columns
through order nine and tested the corrected area inequality on each
representative and its reflection. The final column is an upper bound.
The corrected sweep for r = 5 and c = 7 modulo 1000003 reached length
25 with maximum retained size four through order seven. Its six nontrivial
coefficients agreed with a direct eigenvector recurrence. The rational
comparison option uses the stored table through order nine.

## Pauli words, fixed field degrees and susceptibility

~~~sh
python scripts/test_spin.py
python scripts/spin_cost.py --build 12 --check
~~~

All three tests passed. Exact field counts in a shortest-path calculation
on 177147 strings reproduce 50 minima. The second command regenerated
[data/loop12mod.json](data/loop12mod.json) byte for byte at the prime
1000003 from the full loop denominator, using 87 horizontal samples
and 11 squared field values. The first nine orders also agree with the
integer table. For 205 triples the maximum pole order among roots of
the corresponding cyclotomic factor equals the stated bound, including
zero orders. Ten leading coefficient identities hold modulo the whole
factor. A separate Taylor recursion over 65521 and 1009 checks 16 primitive roots
of orders 3, 5, 7 and 9 in total.
These are finite checks. See the [derivations](paper/appendices/spin.tex)
for the field conventions and precisions.

## Signed fourth derivative checks

~~~sh
python scripts/spin_even_check.py
~~~

The 15 computed amplitudes agree with the signed formulas before
squaring at both primes. The largest strip, of height 14, uses 16384
states through order 31. The [table of exponents and outputs](paper/appendices/spin.tex)
lists every root used. This checks the indicated endpoint coefficients
only. No full pressure polynomial of order 62 was reconstructed.

## Physical response tables

~~~sh
python scripts/test_spin_physical.py
python scripts/spin_physical.py --build 12 --check
python scripts/spin_refine.py
python scripts/spin_filter.py
~~~

All four tests passed. The rectangle program generated [26 rational functions](data/spin12.json)
and regenerated the same file byte for byte using four free rectangles with
widths 39 and 40 and heights 12 and 13. It re-expanded each reconstructed
row through horizontal degree 39. Integer long division gives the reduced
degrees in the [appendix](paper/appendices/spin.tex). Two extra factors
cancel beyond the sharpened bounds. These are the fourth and fifth
cyclotomic polynomials at vertical degrees seven and eleven respectively
for the fourth derivative. The dimension computation reproduced the four
columns of [the layer table](paper/sections/spin_filter.tex). Only orders up
to ten have both extra response layers available in the deposited table.

The regression test of the reference values uses digests of normalized rational
numbers. To compare directly using Poppler, supply a local copy of
[Butera and Comi, arXiv hep-lat/0204007v1](https://arxiv.org/pdf/hep-lat/0204007).

~~~sh
python scripts/check_spin_reference.py path/to/paper.pdf
~~~

The direct comparison passed on the file with SHA-256
`1ab145d7cac329a0ac7cbc740ea7ebee0f16c07eb9a568fa2ad32211f7e9d2ca`.
The parser uses page layout and may need adjustment with other PDF
editions or text extractors. The comparisons include order zero.
For each response the digest input is the sequence of reduced fractions
with a single ASCII space between entries, omitting denominator one.
There is no trailing newline.

| Derivative | Last order in the coupling | SHA-256 |
|---|---:|---|
| 2 | 25 | `0f51881760c4412279a932c1e5bb0ae157d16d888954803f8bf631c72a1b4da7` |
| 4 | 23 | `8a50e832a186ea02b01590494e614aee6e50308d588480210e211940586ad310` |

## Products of spin matrix elements

~~~sh
python scripts/resonance_check.py
python scripts/resonance_chain.py
~~~

All 30 segment comparisons and 40 full-strip checks with nonuniform
site and edge weights passed. The latter include 12 cases with no
admissible ordering and 28 cases involving 92 orderings altogether.
The dynamic program also reproduced 63 signed coefficients independently
computed by the loop transfer for heights 3 through 14. The last two
heights only use bond orders through 22. The [appendix](paper/appendices/resonance.tex)
lists the roots, parameters and normalization. The formulas are proved
for the lowest bond degree at a fixed admissible number of field insertions.

### Directional responses through ten field derivatives

~~~sh
python scripts/resonance_response.py --build 10 --check
python scripts/resonance_gap.py
python scripts/resonance_scale.py
~~~

Two rectangular builds through horizontal degree 48 regenerated the same
55 fractions. The 22 integer cross products with the lower responses
agreed. The first program checked noncancellation for 51 leading triples
and compared 116 leading values modulo 65521. The second compared eight
values at the next order for six triples across both tables. The finite
strip transfer gave 126 leading and 55 next-order matches at 15 choices
of height and weight parameters in the same field. Of those 55 values,
35 were nonzero. The [appendix](paper/appendices/resonance.tex) specifies
the truncation rules, the root choices and the difference between the
bulk and strip tests.

### Reconstructing the full loop-field polynomial

~~~sh
python scripts/polar_second.py --build
python scripts/polar_rebuild.py
python scripts/polar_counts.py
python scripts/polar_filter.py
python scripts/polar_area.py
~~~

The first command reproduced [the table modulo 65521](data/polar12mod.json)
byte for byte from the vacuum eigenvalue. It checked the integer data through
order nine, 352 leading and 264 next-order pole values. The second computed
317 inputs independently from open rectangles as large as 31 by 12, then
reconstructed all 3102 numerator entries including zeros. Its optional
`--from-table` mode reuses the reference data. The counts program verifies
the sufficient input counts, the enclosure for their asymptotic ratio and
seven rows of conditional dimension bounds. The area comparison matches
174 exact coefficients, supplies 38 of the 317 inputs and uses the table
for the remaining 279. The [proof and finite protocol](paper/appendices/polar.tex)
specify the interpolation and the modular checks. These commands need NumPy.

### Recovering integer polynomials from zero-field inputs

~~~sh
python scripts/zero_recover.py --order 5
python scripts/zero_one.py --order 3
~~~

The [integer protocol](paper/appendices/zero.tex) gives the full settings.
Both scripts use the standard library and read the comparison table
only after the box calculation and recovery. Orders 1 through 5 in
the first method and 1 through 3 in the second all matched. At order
5 the first used 25 moments of a 9 by 9 box to recover 35 coefficient
positions. At order 3 the second used a derivative of order 1548 with
171525 internal bits. A separate check used the 46 known polynomials
to generate evaluations for the fixed-coupling integer decoder.
That comparison covers decoding only. The plane error bounds and
Borel formula are mathematical arguments in the manuscript.
The finite checks include the size-bound counterexample at N = 19.

### Temperature endpoints and the uniform low-temperature disk

~~~sh
python scripts/wall_corner.py --n 7
python scripts/bond_corner.py --n 7
python scripts/wall_analytic.py
~~~

The [corner checks](paper/appendices/reproducibility.tex) compare a site
sweep to enumeration through side four. Exact interval lengths give
all 450 edge coefficients in the low-temperature cut at size 15 and
the largest radial coefficient 26/27 for each high-temperature cut.
The pivot tests use powers of 101 for four parameter pairs and sizes
one through seven. They gave 1016 agreements in the raw low-temperature
case and 1016 each in the two high-temperature bases.

The [contour bounds](paper/appendices/contours.tex) use integer
nonbacktracking walk counts through length 240. All six rational
inequalities passed, including the tail over all larger lengths and
the comparison over all cutoffs. The program also evaluates 45 uniform
truncation bounds by exact geometric moments. Only the displayed
decimals are rounded.

## Local phases and cyclic traces

```sh
python scripts/complex_field_check.py
python scripts/cone_check.py
```

All three 14-spin enumerations passed entrywise real comparisons,
reconstruction of 16 complex weights and both norm checks.
The [finite tests](paper/appendices/cone.tex) include 36 rational
comparisons of spin sums and matrix traces on one to four sheets.
At coupling parameter 9/10 the transformed pressure and magnetization
intervals passed exact comparisons with the printed endpoints, including
the order-46 tails. The near-critical scale and the infinite-sheet
argument are separate proofs.

## Direct temperature expansions

```sh
python scripts/thermal_sweep.py --order 17 --mode wall --small
python scripts/thermal_sweep.py --order 23 --mode bond
python scripts/thermal_sweep.py --order 4 --prime 0
```

The [two sweeps](paper/sections/thermal_sweep.tex) passed 54 exact
comparisons to enumerated rectangles. At parameter 2/7 the first
17 low-temperature and 23 high-temperature orders matched the reference
conversions modulo 1000003. The last residues were 544756 and 671984,
with maximum retained dimensions seven and five. At order four the
corresponding results over the rationals were -138/2401 and
171312/5764801. The input variable is the spin activity on the low
temperature side and the independent Bernoulli mean on the high side.

## Adjacent strip widths

```sh
python scripts/test_strip_bounds.py
python scripts/strip_bounds.py --width 12 --q 1/2 --z 1/2 --magnetization --pairs 4 --ratio 65/64
python scripts/strip_bounds.py --width 9 --q 2/5 --z 49/50
```

All six tests passed. Only the tests require mpmath. The sign of
the interpolation remainder is included in the magnetization interval.
The command-line option `--z` denotes the activity $X$. The pressure
interval widths were at most $3.80641\,10^{-11}$ and $0.000436974$.
The [derivation and endpoints](paper/sections/strip_gap.tex) give
the precise normalization of the Perron ratios.

## Two temperature endpoints

```sh
python -B scripts/test_two_temperatures.py
python -B scripts/packed_perimeters.py 20
python -B scripts/two_temperatures.py
python -B scripts/temperature_bounds.py 1 0.4 -n 10 --digits 20
python -B scripts/temperature_bounds.py 0.5 -2 -n 10 --digits 20
python -B scripts/temperature_bounds.py 1 0.4 -n 10 --bits 64 --schur
python -B scripts/weak_thermal.py
python -B scripts/weak_thermal.py --refine
python -B scripts/paired_thermal.py --b=-1/2 --w 4/5 --cold 17 --hot 34 --check
python -B scripts/check_temperature_examples.py
```

The eight tests passed. NumPy is needed for the finite torus and root checks.
The two counters agree at six cutoffs through 12. At order 20, 625 nonzero
entries give 440 activity positions including zeros and 210 hot entries,
all matching the tables obtained independently from the pressure data.
The tenth-order Taylor intervals contain the strip enclosures strictly for
four rational input pairs. For the weak-field comparison the pressure
bounds from widths 12 and 11 lie between 0.93590759 and 0.93621370.
The six pairs of width bounds in the [appendix](paper/appendices/temperatures.tex)
passed exact rational comparisons. The small equal-order checks include
both signs of the interpolation parameter. The numerical root checks
provide diagnostics. The proof of the disk statement uses a determinant
and a zero-free region.

## Four boundary masses

```sh
python -B scripts/test_four_anchors.py
python -B scripts/four_anchors.py
```

Three tests passed. The four-point decomposition and the ratio tests
use rational arithmetic. At Y = 1/2 an independent 52-term sum encloses
the recurrence for the imaginary-field value. The order-ten example
at b = −3/8, w = 99/100 gives full pressure widths about 0.049382,
0.048036 and 0.048001. All four comparisons and the precision
settings are given in the [proof chapter](paper/sections/four_anchors.tex).
The uniform errors in the [next chapter](paper/sections/uniform_field.tex)
are analytic estimates, with separate bounds for quadrature and truncation.

## Pressure and magnetization at several fields

Run from the repository root with assertions enabled. The following checks
need only the Python standard library.

~~~sh
python -B scripts/anchor_table.py
python -B scripts/fixed_field_comparison.py --rebuild
python -B scripts/measure_certificate.py
python -B scripts/measure_witness.py
python -B scripts/moment_witness.py
python -B scripts/test_measure_certificate.py
python -B scripts/check_field_constraints.py
~~~

The first two commands regenerated both tables and checked equality of all
entries with the [stored inputs](data/field_constraints). The pressure
at zero and all 15 rows of each table agreed. The two sets of rectangles
intersect at every auxiliary field. The signed kernel bounds and the four
finite-sign witnesses passed. All nine unit tests passed. The [report](output/checks/field_constraints.json)
gives exact rational offsets, lower bounds, width ratios and the
outward endpoint data. The final command also checks the printed
[table source](paper/appendices/field_rows.tex). Its `--write` option
regenerates the report and that table.

The [moment verifier](scripts/moment_witness.py) proposes a right inverse
using 80-digit decimal elimination. It verifies the residual and the
existence of positive corrected weights by rational inequalities. The
23 exact equations and all-field sign test are explained in the
[proof](paper/sections/moment_witness.tex). The signs took 27, 17, 15
and 28 final intervals for the four measures. The comparison constrains
the specified class of measures. Realization as a spin law is not assumed.

Optional numerical comparisons were also run.

~~~sh
python -B scripts/moment_witness.py --numpy
python -B scripts/check_field_constraints.py --numpy
python -B scripts/reproduce_field_search.py
~~~

The NumPy pseudoinverse gives the same displayed bounds. Using NumPy
1.26.4 and HiGHS 1.16.1 via highspy reproduced both multiplier files
and both witness files after JSON serialization. Other solver builds
can propose different candidates. The stored data checks and the
continuous inequalities are independent of LP optimality.

## Low-temperature moment widths

~~~sh
python -B scripts/test_ordered_moments.py
python -B scripts/ordered_moments.py --evaluate
~~~

All four tests passed. The walk recurrence agrees with direct counts
through length 24. Including the infinite tails gives upper bounds
0.09210447794 and 0.05785880593 on the two contour sums. The three
constants for the perturbation polynomial are 64, 1216 and 12928.
Five rational sufficient orders are 7, 17, 36, 289 and 1900, and
the extra two-field example gives 29. These are tests of the sufficient
condition. Only the order-20 example at K = h = log 2 evaluates
the temperature interpolant here. Its computed interval widths
are below 4.62 × 10⁻²⁴ and 1.93 × 10⁻²³ for pressure and magnetization.
See the [proof and endpoints](paper/sections/ordered_moments.tex).

## Homogeneous scores and temperature doublings

```sh
python scripts/test_dyadic_witness.py
python scripts/dyadic_witness.py --width 9 --bits 62
python scripts/dyadic_witness.py --width 9 --bits 62 --dual
python scripts/check_dyadic.py
```

All five tests passed. They include mpmath controls and a lower-precision
sign check. The final command uses rational arithmetic and compares all
100 enclosures at the two sets of 50 temperatures against the
[stored intervals](output/checks/dyadic.json). With the tails included,
the spin defect lies between 0.00096374 and 0.00096516, the edge defect
between −0.00122828 and −0.00122698. For the separate weak-coupling test
the magnitude of the negative derivative at zero lies between 0.000165
and 0.000166. The [appendix](paper/appendices/dyadic.tex) explains both
the truncation and the outward rounding.

## Sublattice scores and the partition function probe

```sh
python scripts/decimation_check.py
python scripts/test_pressure_probe.py
```

The first command checked the rational bounds in the
[three-point test](paper/sections/decimation.tex). The upper bound on
curvature at absolute rank sum 1/2 was below 10.994. The lower bound on
the zero-field second difference was 0.000201552525. The resulting
lower bound on the maximum error exceeded 0.000003413.
All three [probe tests](scripts/test_pressure_probe.py) passed.
They check dimensions on a 16-site torus, enumerate all 8192 sign
and angle cells of a three-site chain and compare the free-block
acceptance and a reflected likelihood ratio on the 16-site torus.
These are floating-point comparisons. No finite-copy spectral
optimization was performed.

## Local binary codes

```sh
python scripts/test_finite_code.py
python scripts/test_local_exterior.py
python scripts/finite_code.py
python scripts/evaluate_local.py --radius 0 1 2 3 4 5 6 --bracket
python scripts/evaluate_local.py --radius 6
python scripts/check_local_code.py
```

Eight code tests and six angular tests passed. The code tests include
binary row reduction at 64 directions and displacements, enumeration
of 4096 orthants on two sites and checks of both quotients. The
two-site conditional probability was 17/178. The quadrature for the
common factor requires mpmath. The angular tests use floating-point
weights for the finite event and spin sums.

The [machine-readable results](output/checks/local_code.json) store
both interval endpoints, the exact local probability and the trial
success and joint probability bounds for each boundary. The final
command recomputes all 14 brackets by integer row sums, rational
logarithms and directed binary powering. The other driver uses a
directed decimal logarithm. Both produced the displayed intervals.
The two large radius-six counts with plus boundaries, 292725120 and
24632216210, count biased coins before expansion. Only the recursion
was evaluated at this size.

## Four spins, the covariance derivative and pressure lower bounds

```sh
python scripts/test_two_copies.py
python scripts/test_pressure_comparison.py
python scripts/plaquette.py
python scripts/pressure_comparison.py
python scripts/check_four_spin.py
```

The four two-copy tests and three pressure comparison tests passed.
The [appendix](paper/appendices/four_spin.tex) describes the independent
spin, source and loop counts. The [report](output/checks/four_spin.json)
contains 16 series with their leading coefficients, four rational
response rows, 27 three-edge path products and the loop histogram
on a nine-site torus. The report generator compares these fields
exactly. Its determinant check keeps the zero-field exponential as
a rational one so that negative powers remain rational.

The six pressure rows use mpmath at 42 and 65 decimal digits of
working precision. The 15-significant-digit estimates agreed with
the higher precision evaluations to relative error below 6e-15.
Replaying the stored estimates allows relative tolerance 1e-13.
Only the width-seven strip endpoints have directed enclosures.
The numerical ordering of the other values is specific to the
tested parameters.

## Boundary response, moments and critical amplitude

```sh
python scripts/test_screening.py
python scripts/amplitude_bounds.py
python scripts/screening.py
python scripts/check_screening.py
```

Six tests passed, including lattice path disconnection, a graph with
sites removed, finite box comparisons, continuum normalizations and
pressure quadrature on a chain. The [report](output/checks/screening.json)
uses 65536 panels for the two one-dimensional integrals. The [proof](paper/sections/amplitude_bounds.tex)
details the rounding directions and exact comparisons of fifteenth powers.
The replay checks the outward integers for both bounds and both sums.

For radii 1 through 4 the [appendix](paper/appendices/screening.tex)
describes integer histograms and rational propagation of an interval
for half the logarithm of two. The replay checks both exact means and
all four truncation intervals. These errors are relative to the finite
free square. For 14 evaluations of the boundary estimate at two slopes
the reported exponent and bound are numerical. The replay uses 76 decimal
digits of working precision with a relative tolerance of 1e-18.

## Fourier sums, signs and cylinder spectra

```sh
python scripts/test_plane_kernel.py
python scripts/test_winding.py
python scripts/plane_kernel.py
python scripts/sign_projection.py
python scripts/cylinder_check.py
python scripts/check_plane_kernel.py
```

Both suites passed three tests each with NumPy 1.26.4. These check the
bulk symbol, several paths with identical endpoints, a cycle and the
critical diagonal benchmark. The path subset test compares all 256
edge sets on a nine-site path at two noncritical couplings. The
orientation test compares all 256 paired Pfaffians with determinant
roots at another coupling and checks both sign averages. The empty
path uses a single empty term. At width six the matrix-free iteration
agrees with dense diagonalization within 1e-11 absolute error for the
three reported quantities at the test parameters.

The [numerical archive](output/checks/plane_kernel.json) contains nine
Fourier grid rows, six sign averages, 27 cylinder spectra and 23 rows
of differences. The [appendix](paper/appendices/plane_kernel.tex)
gives the parameters and normalization. Replay tolerances are absolute,
1e-10 for the grid, sign and spectral quantities and 0.002 for the
two statistics obtained from small pressure differences. None of
these tolerances bounds the error in a thermodynamic limit.

## Thinning a field

```sh
python scripts/test_random_pins.py
python scripts/test_sparse_angle.py
python scripts/random_pins.py
python scripts/sparse_angle.py
python scripts/check_thinning.py
```

Four tests passed. The torus tests compare four derivatives at three
interior parameter pairs to centered differences of step 1e-5 and
check the inequalities at 27 parameter triples. The plane tests use
three temperatures and four choices of probabilities, including
a nonuniform vector. A separate test enumerates all 16 subsets of
four sites at two different retention probabilities.

The [integer enumeration](paper/appendices/thinning.tex) crosses all
512 spin configurations with all 512 mark sets at each of three
strengths. The [archived report](output/checks/thinning.json) compares
both magnetizations and both pressure intervals exactly. It also
contains eight numerical plane rows. Their two constructions of
the moments were compared at relative tolerance 1e-12 and the
stored rows replayed at absolute tolerance 1e-11.

## Shared signs, gas pressure and pair projection

```sh
python scripts/test_shared_sign_codes.py
python scripts/test_block_projection.py
python scripts/shared_sign_codes.py
python scripts/block_projection.py
python scripts/check_sign_codes.py
```

All four tests passed. With three coupling and field choices and one
or two binary rows the first test compares the three means and
variances with the formulas at relative tolerance 1e-11. Seven matrices
per choice are also checked by direct sign summation at absolute
tolerance 1e-11. A second test sums two independent spin layers.
The remaining tests compare the block moments and conditional sums by
enumeration and the radial integrals by quadrature to within 1e-24.

The [integer calculation](paper/appendices/sign_codes.tex) includes all
4096 two-row matrices on six sites. The three full arrays agree with
the floating-point evaluation to absolute tolerance 1e-12. The
[report](output/checks/sign_codes.json) also contains rational endpoints
for the one-bond estimate and the width-ten strip comparison. It checks
the quadrature results against the two intervals for the right sides.
The separate numerical comparison displays 18 significant digits for
the projection gain. Entries using the soliton mass require the
[additional plasma hypothesis](DEPENDENCIES.md). The default command
checks all stored fields for equality. Use `--write` to regenerate.

## Four layers of rotations

```sh
python scripts/test_rotation_filter.py
python scripts/rotation_filter.py
python scripts/rotation_bounds.py
python scripts/local_rotations.py
python scripts/check_rotations.py
```

Three tests passed. Six free boxes, including two one-dimensional
cases, were checked at unequal site activities to absolute error below
1e-10 in the sign expansion. For a three-by-two box the test formed
all 128 rotation products, then averaged their characteristic
polynomials under three product laws. The computed root moduli
agreed with one to relative tolerance 1e-10. The third test compared
the first four logarithmic derivatives with an independent six-by-six
torus enumeration, checked all leading Schur parameters and compared
the numerical enclosures with the width-ten strip interval.

The [report](output/checks/rotations.json) records 64 polynomials
at q = 1/2 on a free four-by-three box. The integer determinant and
Clifford calculations agree on every sign representative. The
Fourier transform agrees with all 832 rational coefficients from
the spin enumeration. [Pressure enclosures](paper/appendices/rotations.tex)
use 120 terms for the baseline integral, nine scales, Schur data
through orders one to four, and outward rounding. Each of three
activities gave nested intervals. The default command compares the
full report exactly. Use `--write` to regenerate. The width-twelve
cylinder and floating-point quadrature in the example programs serve
as numerical comparisons only.

## Midpoint spins and the two-dimensional determinant

```sh
python scripts/test_polar_series.py
python scripts/test_polar_rotations.py
python scripts/polar_series.py
python scripts/polar_rotations.py
python scripts/check_midpoint.py
```

Both five-test suites passed. The row tests use four midpoint
transformations, direct spin sums on a three-by-three torus, exact
winding coefficients, cylinder power iterations at circumferences
three and five and the certified strip example at q = X = 1/2.
The determinant tests compare sign averages against all spins on
a two-by-four cylinder at three parameter pairs and two source
values. They also check the complex bias ellipse, the interpolation
disk at an imaginary source, and the first two coefficients on
a three-by-three cell grid against direct row replacements. The
zero-bias test compares the first two orders and the baseline with
independent rows, including a centered source difference with step
1e-5 and absolute tolerance 2e-9.

The [report](output/checks/midpoint.json) agrees exactly in the four
rational winding comparisons and in the [finite interpolation](paper/appendices/midpoint.tex).
All 6561 assignments of three values to eight edges were included.
The eight successive reduction ratios were checked against 544/1000
by integer arithmetic. The twelfth-order row values and 32 by 32
momentum grid examples replayed within 1e-12 absolute tolerance.
Their displayed truncation estimates omit rounding and quadrature
errors. The default command compares the report. Use `--write` to
regenerate.

## Three counts on staggered rectangles

~~~sh
python -B scripts/test_brick_series.py
python -B scripts/test_junction_series.py
python -B scripts/junction_series.py
python -B scripts/junction_certificate.py
python -B scripts/check_bricks.py
~~~

Both suites passed six tests. The bond tests compare the two-leg
identity, the physical sum on a four by four torus at three parameter
pairs, the unique gap selector for ternary gap counts at five lengths,
four rational rectangles with direct enumeration and two sweep limits,
a negative-field example and port incidence. The junction tests
compare all 256 assignments on the same torus at four parameter pairs,
reciprocal roots, both cost conventions on an open three by two rectangle,
the inverse map, colors and cuts for six block rows, two third-order
examples and the rational intervals. The inverse uses an absolute
tolerance of 1e-13 and the reciprocal root comparison allows 1e-10.

The [block report](output/checks/bricks.json) reproduces all 14 pairs of
integer coefficients at q = z = 1/2 from direct spin enumeration and
from rational path weights. Both rational pair enclosures contain
the independently calculated width-six strip intervals before display
rounding. The [appendix](paper/appendices/bricks.tex) specifies the
scaling and log bounds. The separate floating-point rows are compared
within 1e-12. Use `--write` on the last command to regenerate the report.
The examples do not implement arbitrary algebraic number fields or test
an asymptotic running-time claim.

## Rotations, stationary chains and directional errors

~~~sh
python -B scripts/test_junction_rotation.py
python -B scripts/test_markov_rows.py
python -B scripts/test_directional_mass.py
python -B scripts/junction_rotation.py
python -B scripts/markov_rows.py
python -B scripts/contour_rows.py
python -B scripts/directional_mass.py
python -B scripts/check_markov.py
~~~

All five rotation, seven chain and four directional tests passed.
The path test compares exact sums and means from 65,536 spin
configurations with 1,296 path assignments at each of three rational
parameter pairs. It also checks the local determinant, an order-two
cut comparison, reciprocal roots numerically and two strip brackets.
For the chains, tests include length-six weights, a sampled complex
disk identity, the first coefficient and the independent-row limit,
different circumferences, a dense matrix with eight states, direct
enumeration on a three by four rectangle and both finite-lattice
differences. The directional tests cover 42 isotropic parameter pairs,
three anisotropic comparisons with a grid and the rational example.
Cylinders of circumferences three through six were compared with
circumference twelve at six parameter pairs. These spectral comparisons
are numerical, with a 1e-13 allowance for observable differences.

The [report](output/checks/markov.json) is regenerated by adding
`--write` to the last command. It records 305 area-weighted run entries
through half-perimeter ten. Their 75 nonzero isotropic terms agree with
the packed calculation. Two binomial convolutions reproduce the
coefficients obtained by the derivative recurrence at both choices of
the transition parameter. All seven pressure and magnetization pairs
contain the corresponding independent strip intervals before decimal
rounding. The [calculation appendix](paper/appendices/markov_rows.tex)
gives the field conventions, exact scaling and example at circumference
six. The small two-direction computations use row sweeps. The
asymptotic cut algorithm is proved separately in the manuscript.

## Rebuilding from a clone

The build starts with XeLaTeX, BibTeX and two further XeLaTeX passes.
A longer contents page can shift the references. The builder allows up
to two additional passes if the labels are still changing and rejects
remaining warnings, missing characters or overfull boxes.

An independent clone of revision `406d8c6` rebuilt both editions and passed the concordance,
numbering, activity, stepped boundary, corner, seven strip and twelve local trial checks.
The PDF byte streams differed. All pages rendered
identically with Poppler at 980 pixels on the longer side. That check covers the material
in that revision.

An independent clone of `90c6b66` rebuilt both editions with identical
page renderings at the same resolution. It passed the concordance, numbering,
eight construction tests and four rational tests, and reproduced the
column-selection and three-sweep demonstrations.

A clean clone of `00c4821` passed the concordance and both builds with
150 common labels and nine references. The four return tests passed and
the full return report reproduced. Both PDF renderings agreed page by page.

An independent clone of `2e359ce` rebuilt both manuscripts with 194 labels and
twelve references. The four shifted-cut tests and the full series report
passed. Renderings of the English and Chinese pages agreed with the stored PDFs.

Revision `665228a` was independently cloned and rebuilt with 209 labels
and thirteen references. The six matrix-product tests and full moment
reconstruction passed, including ten primes at q = 1/2 and the comparison
through order 47 at q = 3/5. The concordance passed and all pages of both
PDFs rendered identically to the stored versions at the resolution above.

The independent checkout of `23d4649` passed the concordance, both builds
with 244 labels and fourteen references, and all six half-row tests. All
pages rendered identically to their committed counterparts at 980 pixels.

The independent clone of `d349ae2` passed both builds with 272 labels
and fourteen references. The concordance, six scalar tests and both
angular examples passed. All pages rendered identically at 980 pixels.

Revision `c1447ca` passed a clean build with 302 labels and fifteen
references. The concordance, six boundary tests and the full replay
of all five fields and three pressure enclosures passed. Both editions
rendered identically to their stored versions at 980 pixels.

An independent clone of `6278548` passed the concordance, the two builds
with 330 labels and seventeen references, and four exact tests. Both
editions rendered identically to the stored pages at 980 pixels.

A clean clone of `b34af8d` passed the concordance, four filter tests,
the degree and synthetic-measure checks, and both manuscript builds.
The 338 common labels, seventeen references and all rendered pages agreed.

A clean clone of `b313010` passed the concordance, seven inverse-series
tests and four interval calculations. Both builds had 354 common labels
and 21 references. Every rendered page agreed.

A clean clone of `87e5391` passed the concordance, four reconstruction
tests, the complete sample replay and the degree-13 rectangle calculation.
The two editions had 370 common labels and 23 references. All rendered
pages matched the published versions.

A clean clone of `5f86cd3` passed the concordance, all three critical
tests and the exact and floating parts of the critical report. The two
builds had 389 common labels and 24 references. Their rendered pages
matched the published versions.

From the clean clone at `87e5391`, a separate invocation without
`--cache` or `--replay` regenerated all 462 samples and both degree-46
tables. The entire certificate matched byte for byte, including the
SHA-256 recorded above.

A clean clone of `32c204f` passed the concordance, five noncritical
tests and the ten uniform bounds. Both editions had 401 labels and 27
references. The rendered pages matched in full.

A clean clone of `ce05777` passed the concordance, four first-zero tests
and five graph calculations. Both editions had 418 labels and 33 references.
All pages of both rebuilt manuscripts matched the published renderings.

The clone check on `1a0182a` flagged three source line links after a
formatting edit. The corrected checkout `dc313a4` passed the concordance,
four walk tests and the determinant and path calculations. Its two PDF
editions matched at every rendered page, with 438 labels and 35 references.

A clean clone of `0c9f3f9` passed the concordance, the six quadrature
tests and the seven uniform-width calculations. Both rebuilt editions had
454 labels and 37 references. Every rendered page matched.

A clean clone of `5ee73c2` passed the concordance, six contour tests,
the contour report and both builds. All 137 English and 132 Chinese pages
matched the published renderings, with 476 shared labels and 39 references.

A clean clone of `dc0483e` passed the six chain tests, both builds, the
concordance and the chain certificate replay. All 149 English and 143 Chinese
pages rendered identically, with 514 shared labels and 41 references.

A clean clone of `05a56cf` passed both builds, all seven majority tests,
the concordance and the majority report. All 159 English and 152 Chinese
pages rendered identically, with 554 shared labels and 41 references.

A clean clone of `ad19d30` passed both builds, all four plus-boundary
tests and the concordance. All 166 English and 160 Chinese pages rendered
identically, with 584 shared labels and 48 references.

A clean clone of `b93ad3b` passed both builds, the concordance, four field
tests and the field-series report. All 175 English and 169 Chinese pages
rendered identically, with 609 shared labels and 48 references.

A clean clone of `d4d10ed` passed both builds, the concordance, all 15
response tests and the reconstruction of the probability table and report.
All 184 English and 178 Chinese pages rendered identically, with 643 shared
labels and 50 references.

A clean clone of `6c44110` passed both builds, the concordance, all 13 local
tests and the local reconstruction report. All 191 English and 184 Chinese
pages rendered identically, with 668 shared labels and 50 references.

A clean clone of `17edb69` passed both builds, the concordance and all four
temperature tests. All 199 English and 192 Chinese pages matched when rendered.
The builds shared 702 labels and 50 references.

A clean clone of `dbb4680` passed both builds, the concordance, 17 tests of the
local evaluator and joint region, and the field report comparison. All 207
English and 201 Chinese pages matched when rendered, with 735 shared labels
and 50 references.

A clean clone of `91e4bc1` passed both builds, the concordance, eight field
tests and the directional report. All 218 English and 210 Chinese pages
matched when rendered, with 778 shared labels and 50 references.

Revision `a3bedfd` rebuilt from a separate clone. The concordance, seven
coefficient tests and the high-area report passed. All 227 English and 219
Chinese pages matched the committed renderings. There were 817 common
labels and 52 bibliography entries.

A separate checkout of `e3df47e` passed both builds, the concordance, five
pole tests and the reconstruction of all 164 leading coefficients. Rendered
images agreed on all 238 English and 229 Chinese pages. The editions shared
846 labels and 53 bibliography entries.

The independent clone of `c7e70e6` passed the concordance, both builds,
twelve tests and full regeneration through directional order eight. The
243 English and 234 Chinese pages agreed with the committed renderings.
The editions shared 864 labels and 53 bibliography entries.

Revision `86afaa4` passed the separate clone build, the concordance, seven
loop tests, full regeneration of the nine-order table and the field report.
All 256 English and 247 Chinese pages matched when rendered, with 912 shared
labels and 56 references.

A separate checkout of `1b76f69` passed both builds, the concordance,
eleven loop tests, the 450-entry coordinate comparison and the seventh-order
sweep. All 261 English and 252 Chinese pages matched when rendered. The two
editions had 928 common labels and 56 bibliography entries.

A separate clone of `23f59f4` passed the concordance, both builds,
seven regression tests and the coefficient and tail comparisons.
All 263 English and 255 Chinese pages agreed when rendered. The
editions had 935 common labels and 59 references.

Revision `943aa83` passed the independent clone build, concordance,
three spin tests, 205 pole checks and ten leading coefficient comparisons.
All 273 English and 263 Chinese pages matched after rendering. The two
editions had 958 common labels and 62 references.

A separate checkout of `410e9fa` passed the two builds, concordance,
three spin tests and all 15 signed two-field comparisons. Its 280 English
and 269 Chinese pages matched when rendered. Both editions had 976 labels
and 63 bibliography entries.

An independent checkout of `2526b75` passed the two builds, concordance,
four physical-response tests, exact reduction and the dimension counts.
All 285 English and 274 Chinese pages agreed when rendered. The editions
had 991 common labels and 65 references.

A separate checkout of `38f6aa2` passed the two builds, concordance,
30 segment tests, 40 weighted tests and 63 loop comparisons.
All 293 English and 282 Chinese pages rendered identically.
Both editions had 1013 common labels and 65 references.

A separate checkout of `11c7e87` passed the two builds, concordance,
regeneration of all 55 fractions and the gap and finite-strip checks.
All 303 English and 290 Chinese pages rendered identically.
The editions had 1033 common labels and 65 references.

A separate checkout of `9904289` passed the two builds, concordance,
the old selection tests, both modular reconstructions, the area comparisons,
the rational integral enclosure and the conditional dimension counts.
All 313 English and 300 Chinese pages rendered identically.
The editions had 1055 common labels and 65 references.

A separate checkout of `a52c9f1` passed the two builds, concordance
and the full zero-field box comparisons for orders 1 through 5
and 1 through 3 respectively. All 324 English and 311 Chinese pages
rendered identically. Both editions had 1093 labels and 65 references.

A fresh checkout of `0a5fe6a` passed both builds and the three
temperature-end checks. Both editions agreed on 1112 labels and
65 references. The rebuilt 332 English and 319 Chinese pages all
rendered identically to the corresponding committed pages.

A fresh clone at `5a2016f` passed both builds, the concordance and
the two programs for phases and cyclic traces. The two editions agreed
on 1141 labels and 71 references. All 343 English and 329 Chinese pages
matched the published renderings.

At `1dfdd1c`, a separate clone rebuilt both PDFs, passed the
concordance, checked 1149 labels and 71 bibliography entries, and
repeated the three temperature expansion commands and the default
order-seven run. All 345 English and 331 Chinese pages matched on rendering.

A separate checkout of `f0aca0d` passed the concordance, build, numbering
and adjacent-strip commands. The 1160 labels and 74 references agreed.
All 349 English and 335 Chinese pages rendered identically to the stored PDFs.

A fresh clone of `7f4c572` reproduced the two-temperature commands
and the six pairs of width bounds. The concordance and the 1199 labels
and 77 references passed. The 362 English and 348 Chinese pages rendered
identically to the committed versions.

A separate checkout of `c8a7be0` passed the concordance, compilation,
four-mass tests and width examples. Both editions had 1215 matching
labels and 78 matching references. All 368 English and 353 Chinese
pages rendered identically to the published files.

At `d9f28bd` a fresh clone passed both builds, the concordance, nine
tests and the field certificates. The two sets of 15 rows were reproduced.
The solver replay with HiGHS 1.16.1 and NumPy 1.26.4 matched all four
candidate files after JSON normalization. The editions agreed on 1238
labels and 79 references. All 377 English and 361 Chinese pages matched
the committed renderings.

A fresh clone of `eb844f0` passed the concordance, both builds, four
ordered-moment tests and the order-20 computation. The editions agreed
on 1251 labels and 81 references. All 381 English and 366 Chinese page
renderings matched.

A separate checkout of `703af31` passed the concordance, both builds,
all five doubling tests, the interval checks and both width-nine
commands. The two editions agreed on 1268 labels and 83 references.
All 387 English and 371 Chinese pages matched the archived renderings.

A fresh clone of `2d35965` passed the concordance, both builds, the
rational sublattice certificate and all three probe tests. The two
editions agreed on 1282 labels and 83 references. All 392 English and
376 Chinese pages matched the archived renderings.

A separate clone at `9d3bd2a` passed the concordance, both builds, all
14 local tests and the local probability commands. Both editions had
1296 matching labels and 84 references. All 399 English and 383 Chinese
page renderings matched.

A separate clone at `65fe185` passed both builds, the concordance,
seven tests, both example programs and the four-spin report replay.
The 1327 labels and 86 references agreed. All 410 English and 393
Chinese page renderings matched.

A separate clone at `2745113` passed both builds, the concordance,
six screening tests, the amplitude and boundary programs and the
certificate replay. The 1372 labels and 90 references agreed. All
425 English and 407 Chinese page renderings matched.

A separate clone at `177bec1` passed both builds, the concordance,
the two three-test suites, the three example programs and the
plane kernel report. The 1404 labels and 98 references agreed.
All 434 English and 417 Chinese page renderings matched.

A separate clone at `8f81bae` passed both builds, the concordance,
four dilution and sampling tests, both examples and the thinning report.
Both editions shared 1425 labels and 99 references. The 442 English and
424 Chinese pages rendered identically to the committed copies.

A separate clone at `7cd3b86` passed both builds, the concordance,
four sign and block tests, both examples and the full sign report.
Both editions shared 1460 labels and 105 references. All 453 English
and 435 Chinese pages rendered identically to the committed copies.

A separate clone at `591e957` passed both builds, the concordance,
the three rotation tests, the three examples and the exact report.
The 1483 common labels and 108 references matched. All 463 English
and 444 Chinese pages rendered identically to the committed copies.

A separate clone at `0adc7e0` passed both builds, the concordance,
both five-test suites, the two midpoint examples and the report.
The 1525 common labels and 113 references matched. All 478 English
and 459 Chinese pages rendered identically to the committed copies.

A separate clone at `40fbf74` passed both builds, the concordance,
both six-test suites, the junction example, interval program and
block report. Both editions shared 1555 labels and 115 references.
All 489 English and 468 Chinese page renderings matched.

## Concordance

Run the following command with Python 3.10 or later at the repository root.

~~~sh
python scripts/coverage.py
~~~

It checks the set of 299 distinct source IDs and the format of the stored SHA-256 fingerprints.
It checks that source cross-links refer to known records, that each editorial assignment points
to a unique label in the TeX files, and that the published table matches these inputs.
It cannot authenticate unpublished files from their fingerprints alone or establish the
mathematical correctness of a proof.

## 中文说明

先用 XeLaTeX 和 BibTeX 编译，再比较两版的全部标签与文献编号。若目录变化使交叉引用尚未稳定，构建程序会再运行至多两次 XeLaTeX，最后依旧检查警告、缺字与越界。前两项算术核验使用 Python 标准库，可在不编译的情况下运行。矩形直接枚举覆盖四阶，启用与关闭间隙分解时的三组有理数比较覆盖九阶。另在 Y = 9/25 处精确复算到十三阶，并在模 1000003 下复算到十七阶。两张表之间的多项式恒等式已检验至四十六阶。该项测试把压强表作为输入，不能由此推出已经从晶格独立复算了四十六阶。

角矩阵程序另需 NumPy。对边长一至八的角，核对了切割的边缘分布和 510 个主元余数。两组参数下分别对 12 张拼合图作构型枚举，核对带根分子与配分函数。非均匀矩形使用全部 65,536 个构型复算。另在模 1000003 下用双向扫描检验到 23 阶。独立检出版本 `406d8c6` 后，重跑对照表、编号、活度、台阶边界、角矩阵、七份条带和十二份局部证书核验，均已通过。两版 PDF 重新编译所得文件与仓库文件字节不同，以长边 980 像素逐页渲染比较一致。

行转移的小尺寸测试共十项，均通过。七份证书在生成后又从压缩的整数数组独立读取并核验。默认命令不调用浮点分解。可用 `python scripts/check_transfer.py --case 7` 单独核验压强区间最窄的一组。参数 `--generate` 会用新候选替换七份数组和报告，复核已有结果无需使用。

两矩阵的十二组试探分别使用第五和第七组条带的压强上端点。先检验这两个条带，再运行 `python scripts/check_local.py`。局部检验程序只需标准库，按有理数验正定性和二次不等式。另用宽度 39 和 77 的条带生成十二组新试探，均通过有理数检验，部分末位有差异。正文所列区间对应已保存数组。未据此认定试探达到全局最优。

角矩阵与中心构造的八项小尺寸测试、有理数计算的四项测试均通过。宽度 47 的选列演示用浮点数。对 q = 3/5，直接有理数程序分别在 X = 10⁻⁵、10⁻⁹ 运行至 8 位、20 位精度，所得区间包含独立计算的五列条带区间，并达到目标宽度。X = 1/4 时的三次示例扫描各用 96、102、106 次有理数旋转。弱场下保守的先验参数可能代价很高。

独立检出版本 `90c6b66` 后重建两版 PDF，逐页渲染均一致。对照表、编号及最近两组共十二项测试通过，另复现选列和三轮有理数扫描示例。

回返算子的四项测试通过，包括排列编码、与有限图自旋枚举的比较、方格系数以及多元核与协方差。q = 3/5 时，逐路径计算到五阶，固定集合递推到十阶，都与压强表精确相符。另在五张图上直接构造 1、2、7、11、73 阶回返矩阵，收缩性超差、前十个循环向量的等距缺陷和复活度预解式误差均小于 10⁻¹²。矩阵检验使用浮点数。

独立检出 `00c4821` 后，对照表、编译、150 个共同标签和九条引用核验通过，四项回返测试通过，报告复现，两版 PDF 逐页渲染一致。

偏移切口与混合迹的四项测试通过。接缝交换使用有理数系数，其余用浮点数。局部矩阵更新在 q = 3/5 时匹配十一阶有理数和四十六阶模 1000003 余数，四十七阶余数另用下述乘积列法复核。环境平方模式另核对低阶系数和第 2、4、12、16、20、24 阶的精确误差以及第 32、40、44 阶的模素数误差。二阶误差为零。最后一条可选命令需要 mpmath，检验的是数值试探。

独立检出 `2e359ce` 后，两版稿件编译、194 个标签、十二条参考文献、四项偏移切口测试和完整的级数报告复现均通过，逐页渲染一致。

乘积列法在 q = 1/2 处重跑十个素数域，用九个素数重建 47 个有理数系数，第十个素数额外核对。前 46 阶与压强多项式在该点的求值一致。在 q = 3/5 处另按模 1000003 验证到第 47 阶，与环境法相符，包括第 47 阶余数 769352。两种方法共用局部扩张及级数算术。六项辅助测试均通过，其中三张环面只作计算区间的包含关系比较。q = 3/5、X = 1/2 处，十九阶矩给出的两个区间均包含宽度 85、86 的条带结果。

独立检出 `665228a` 后，重建了两版论文，209 个标签及 13 条文献相符。对照表、六项矩阵乘积测试和完整矩重建通过，包含 q = 1/2 处的十个素数和 q = 3/5 处至 47 阶的比较。两版 PDF 逐页渲染一致。

半行及紧算子相关的六项测试通过。固定 q = 3/5，有理数核验包括 X = 7/13 处高 1 至 3 的奇偶宽旋转式、X = 9/10 处高 1 和 2 的中心迹，以及 X = 5/8 处周长 2 至 4、增加 1 至 3 行时的开端缩并。级数测试包括有理数截断参数 2、6 和模 1000003 的 32 阶简并情形。方盒残差与一维驻点使用浮点数。X = 9/10 时一维驻点的压强约为 0.76440973，最大残差小于 2 × 10⁻¹⁶，而有理数试探给出压强大于 0.76827655。严格不等式由正文解析证明。有限维残差不能验证极限中的稠密值域。

独立检出 `23d4649` 后，对照表、两版论文编译和六项半行测试均通过。244 个标签和 14 条文献相符。两版逐页渲染一致。

角向标量递推的六项测试通过。核验涵盖 X = 7/15 时从一阶和二阶方角分别扩张一步，对长度不超过三的所有字直接枚举并作级数除法至三阶，以及选定字的额外补零检验。另一个三原子示例只验误差分子的恒等式。q = 3/5 处生成系数后再读取压强表，有理数七阶、模 1000003 十阶均吻合。第十阶系数乘十的余数为 981082。程序缓存子集和，高阶时内存需求增长很快。

独立检出 `d349ae2` 后，两版论文各有 272 个标签、14 条文献。对照表、六项角向测试及有理数和模素数两次递推均通过，逐页渲染一致。

连续正边界概率的完整复算在 q = 1/2 处重新生成五个素数域的数据及逐步维数。前四个素数乘积为 94 位，另加一个素数核对，各域最终维数均为 15。24 个概率比的 23 阶系数与原件一致。快速模式跳过生成余数。两种模式都核验居中重建、更新恒等式、首项、正根形式代回、压强表比较及三个实场参数的区间。六项测试通过，包括与角向递推的低阶比较、枚举至长度五的区间覆盖、篡改数据检出、原子权重下界向下舍入至零、模素数首项抵消及有限条带检验。条带部分在三组参数、宽度二至五使用浮点数。三个实场参数下，两种边界压强区间都包含同一耦合处 47 阶矩给出的区间。

**核验程序修订**  原检查要求实数和模素数的首项阶数完全相同。当 q = 1/10、模 29 时，第四个更新系数的两个六阶贡献抵消，七阶余数为九。修订后直接核对预测阶的余数并检查更低阶为零。有理数约化与模素数计算至七阶逐项相符。q = 1/2 的已存数据不受影响。

独立检出 `c1447ca` 后重建两版稿件，302 个标签和 15 条文献相符。对照表、六项边界测试以及五个素数域和三组压强区间的完整复算均通过，逐页渲染一致。

协方差损失和平移级数的四项精确检查通过。在 q = 3/5、X = 5/8 的全正外边界 4 乘 3 矩形上枚举 4096 种构型，检验四种固定条件下互异三点的协方差乘法界、邻点下界和依次固定两个中间点的损失。三原子示例在平移量 0、1、5 下逐项核对到 12 阶。无穷支撑、可求和性和精确半径以正文证明为依据。

独立检出 `6278548` 后，重建的双语稿件有 330 个标签和 17 条文献。对照表及四项精确测试均通过，两版 PDF 逐页渲染一致。

精确矩的程序在 q = 1/2 处重现三组充分平移阶数 31、211、6824 及多项式次数 18、51、493。对带原子和均匀部分的示例测度做了八次有理数二分检验。另四项测试涉及多项式恒等式、加权矩、四个有理节点上的插值及奇异矩阵对的拒绝。插值例子中直至四阶的矩相同，五阶差值与公式相符。23 个精确 Ising 矩对应的精度界有明确前提，不能只凭已有的 23 阶 Taylor 数据使用。

独立检出 `b34af8d` 后，核对了对照表、四项多项式加权测试、次数及示例测度，双语稿件的 338 个标签、17 条文献和全部页面渲染均吻合。

压强到反演多项式的变换核对了全部 700 个存储位置，三个有理温度上的正反变换一致至 46 阶。七项测试全部通过。四组区间及磁化率的 47 个计算系数见[弱场报告](output/checks/inverse.json)。与 OEIS 主条目的外部比对限于 0 至 26 阶。t = 1/19 处部分和与严格区间共用反演表。

独立检出 `b313010` 后，对照表、七项反演测试及四组区间复算通过。重建的两版稿件有 354 个共同标签和 21 条文献，逐页渲染一致。

另一次完整复算从空缓存和局部矩阵出发，先生成 [462 组模素数样本](data/word46.json)，再插值并重建整数，最后才读取两张原表比较。十三个素数的乘积有 303 位二进制数字，第十四个素数另验全部系数。反演表 700 个位置和压强表 2208 个位置全部相符，两表来自同一条计算路径。矩形扫描另用不同网格复核至 13 阶。四项测试通过，包括五阶禁读原表的复算和检出额外素数下的篡改。重放样本只验证样本之后的步骤。重新生成时不用已有缓存即可从头计算。

独立检出 `87e5391` 后，对照表、四项重建测试、全部样本的重放及矩形法的 13 阶计算通过。重建的两版稿件有 370 个共同标签、23 条文献，逐页渲染一致。

[临界计算报告](output/checks/critical.json)分列有理证书与浮点结果。四个 46 阶补项方程的尾系数与主二项式系数之比下界均超过 0.2423，各自的极限振幅用整数十五次幂比较给出区间。两项情形另用二阶行列式复核。三项测试通过，含导数、系数匹配和小场极限。另附 24 组浮点求值及四组纯幂对照。符号部分仅需标准库，浮点检验使用 mpmath 1.3.0。这些检验没有给出 46 阶近似相对于物理真值的误差界。

独立检出 `5f86cd3` 后，对照表、三项临界测试、有理与浮点报告均通过。重建的两版稿件有 389 个共同标签和 24 条文献，逐页渲染一致。

[非临界区间报告](output/checks/phases.json)包含十组固定温度的全场误差界和两个自由方盒的端点数据。五项测试通过。三组耦合下分别枚举三乘三方盒的全部 512 个构型，在 q = 21/50 时识别出半径一的方盒无法给出上界。另比较十二组参数下的直接反演与分段区间，从五阶扫描禁读原表求值，并检验两个极端切分点与极强、极弱两种外场。表内相对误差以真值作分母，q = 1/2 的磁化误差上界超过二。

独立检出 `87e5391` 后，另一次完全不读缓存和样本的复算生成了 462 组数据与两张 46 阶表。全部证书字节和上列 SHA-256 摘要均一致。

独立检出 `32c204f` 后通过了对照表、五项非临界测试与十组一致界复算。两版均为 401 个标签、27 条文献，逐页渲染一致。

首个虚场零点的四项测试通过，含四个带标号顶点的全部 64 张简单图、四圈上从零调节的全部 32 种单步变化、反向次序和重根。[五组有理核验](output/checks/matching.json)共 26 步，其中 20 步前后最大根的区间严格分离，另六步前后多项式完全相同。角度上界用反正切的交错级数复核。

独立检出 `ce05777` 后通过对照表、四项首零点测试和五组图计算。两版均为 418 个标签、33 条文献，逐页渲染一致。

路径树的四项测试通过。两列局部计数直接核对到 9 阶，三组温度下的两种谱矩计算一致到 46 阶。从 Butera 和 Pernici 表 I 另行提取的 24 个二聚体系数逐项一致，仓库程序离线核对摘要。该外部表未核对后续阶数。[核验报告](output/checks/walks.json)含 976 位负行列式。上界单独使用 6314 个路径类型，七组正耦合各用 248 个类型。所有分母、符号和向外舍入均用有理算术检验。另用 NumPy 搜索得到与保存文件逐字节相同的向量，跨平台复算以有理不等式为准。

独立检出 `1a0182a` 时发现排版后有三处源码行号偏移。修订版 `dc313a4` 通过对照表、四项游走测试与行列式和路径复算。两版均为 438 个标签、35 条文献，逐页渲染一致。

谱求积六项测试通过，含 25 原子分布的 1 至 16 阶两套规则、四原子分布的分段积分与独立对数比较、奇异矩、端点、无表 5 阶、相对宽度单调性以及与反演和 Schur 区间取交。[46 阶报告](output/checks/spectrum.json)给出七组温度的全场界及两个单点例子。全场宽度针对精确求积，单点结果另含向外舍入。外部输入的支撑上界需独立证明。

独立检出 `0c9f3f9` 后通过对照表、六项求积测试与七组全场宽度复算。两版均为 454 个标签、37 条文献，逐页渲染一致。

低温轮廓六项测试通过。闭游走按面积枚举到长度 12，另在三乘三方盒逐一核对 512 个自旋构型，用三组参数比较配分和。三组温度的 141 个半径均通过有理核验，NumPy 搜索在本机重新生成相同文件。[复算报告](output/checks/contours.json)列出面积摘要、四组余项、相对误差及弱场算例。余项计算独立于压强系数表，单点求值另用前 46 阶压强系数。零场指正场右极限。

四条带及正权链部分通过六项测试。条带的独立计算重现 36 阶以内全部 1368 个系数位置。13 阶由矩形重新生成。[证书](output/checks/chains.json)列出三套密度估计、六阶负行列式、三个行列式的变号检验和对数上界多项式。对数矩的导数检验覆盖 64 个子区间。

从远端独立检出 `5ee73c2` 后，对照表、六项轮廓测试、轮廓报告和两份编译均通过。英文 137 页和中文 132 页逐页渲染一致，两版共有 476 个标签和 39 条参考文献。

端点拟合和多数规则部分的七项测试通过。在五个图、两个场值下直接求和核对标记分量与删边公式，另从键展开检验至六阶。两种算法核对 1081 个正整数，两份系数表在六个温度上给出的 276 个有限权重完全相同。[报告](output/checks/majority.json)另列出三组端点拟合界。九步记忆的 [248 项证书](data/response_gap.json)用有理运算复核。

从远端独立检出 `dc0483e` 后通过六项链表示测试、两份编译、记录对照和链证书重建。英文 149 页与中文 143 页逐页渲染一致，两版共有 514 个标签和 41 条参考文献。

正边界部分的四项测试通过。对两行三列矩形中的全部嵌套区域和标记点，在两个温度各检验 1458 例分子非负性。另核对非均匀场钉点、翻转边界代价，以及边长一到三的方盒内至十阶的累积量指数和标记点乘积。测试中曾因整数零参与除法而引入浮点数，已改为全程分数并检查系数类型。极限零点位置使用外部实场表面定理与正文中的解析证明。

从远端独立检出 `05a56cf` 后通过两份编译、七项多数规则测试、记录对照和报告重建。英文 159 页与中文 152 页渲染一致，共有 554 个标签和 41 条参考文献。

从远端独立检出 `ad19d30` 后通过两份编译、四项正边界测试和记录对照。英文 166 页与中文 160 页渲染一致，共有 584 个标签和 48 条参考文献。

全场逼近通过四项测试，覆盖两个温度的六阶重建、二项权重、差分恒等式、47 个反演矩、压强和、六个积分，以及三条临界曲线各四个外场上的求导。[复算报告](output/checks/field_series.json)分别给出 32 位精度的充分阶数、三组 46 阶有理区间解、16 至 46 阶的数值比较。没有生成充分阶数处的多项式。符号证明依次核对了 46、44、42 个有限项和各自无穷尾部的统一下界。振幅区间只适用于近似式。

从远端独立检出 `b93ad3b` 后通过两份编译、记录对照、四项全场测试和结果重建。英文 175 页与中文 169 页渲染一致，共有 609 个标签和 48 条参考文献。

抽样、关联和覆盖共通过 15 项测试，含 144 个双副本多项式恒等式、三角形四阶与四边形三阶的逐键插值、从头生成六阶及低阶存活概率。两种变换复现了[有理权重表](data/bernstein46.json)的全部 4371 个整数，两张输入表有关联。四个温度的原点及最近邻关联与磁化率下界检至 46 阶，各取六个位移用八阶方形环面直接复核至四阶。[复算报告](output/checks/response_laws.json)还含零场频率界和两组五阶正方环面算例。两种方法给出的平面区间均有交集。

带负接缝的三、四、五边形及由一条边连接的两个负三角形逐项检至 30 阶。最后一例的单点定理只覆盖第 6 阶以下。零场奇偶公式另在四个温度、四个尺寸上用 80 位十进制精度比较整数转移迹，相对差均小于 1e-65。非零场下另对两组参数枚举了三阶方形环面的所有自旋。

从远端独立检出 `d4d10ed` 后通过两份编译、记录对照、15 项响应测试及权重表和报告重建。英文 184 页与中文 178 页渲染一致，共有 643 个标签和 50 条参考文献。

局部递推通过 13 项测试。[局部报告](output/checks/local_growth.json)先生成级数和插值表再读入张量路线的结果。q = 1/2 七阶计算访问 1573 个点状态、6070 个键状态和 133161 个分量项。独立生成六阶表共 91 个整数，全部相符。反转删边顺序后用新变量在 q = 2/5 核对至五阶，并以直接自旋和验证三个图在四个参数下共 104 个导数。t = 99/100 处的界假设积分精确，未进行嵌套数值积分。另对三角形枚举随机环境，检验十阶单点系数、实场替换和对数误差。五点森林的 32 个构型复现了三角不等式的六阶反例。

从远端独立检出 `6c44110` 后通过两份编译、记录对照、13 项局部测试和报告重建。英文 191 页与中文 184 页渲染一致，共有 668 个标签和 50 条参考文献。

温度和分量估计通过四项测试，含常数的有理界、46 个临界列号、46 阶单项的三十次幂比较和五个有理参数的级数估计。三阶方形环面上，在两组耦合下分别比较 t = 1/4 和 3/4 的分量权，共覆盖每组 19 个含根且不超过三个点的连通集。约去与场无关的权重后取九次幂即可作有理数比较。这些测试没有验证[额外的标度和比热假设](DEPENDENCIES.md)。

局部求值的 14 项测试和联合区域的三项测试通过。五组五阶区间均包含四十六阶对照区间，27 组磁化投影的两端与求积值有理数精确相等。四组临界计算验证了多数规则放宽类与利用谱正性的压强宽度比较。详见[算术附录](paper/appendices/fields.tex)。

从远端独立检出 `17edb69` 后通过两份编译、记录对照和四项温度测试。英文 199 页与中文 192 页渲染一致，共有 702 个标签和 50 条参考文献。

横纵耦合独立时的矩形插值在二到十阶给出 88 个非零项，合并后与各向同性表一致。三次张量扫描均与矩形法相符，前四个有理函数通过符号核对。物理变量与反演变量的八项求值测试通过，详见[分方向计算附录](paper/appendices/directional.tex)。

从远端独立检出 `dbb4680` 后通过两份编译、记录对照、局部求值和联合区域的 17 项测试及外场报告重建。英文 207 页与中文 201 页渲染一致，共有 735 个标签和 50 条参考文献。

两套变量的比较、分子计数与环扫描共四项测试通过。五个模素数样本的 450 个位置全部相符。反演轨道逐点枚举复现维数表的三个精确列并核对修订后的面积界。末列只给上界。七阶双向扫描最长用到 25 列，最大保留维数四，六个非平凡系数都与直接递推相符。

环展开通过七项测试，含三乘三环面 512 个自旋构型的直接求和。七个素数重建了[九阶表](data/loop9.json)，另用辅助粒子移动核对 60 个极点首项。[场区间报告](output/checks/loop.json)列出三个样本的谱区间包含关系、高温弱场的区间宽度，以及一个九阶压强误差上界超过 175306 的样本。该点的实际截断误差未知。

整数重建及有限长度算法的十二项测试通过。八阶整表由条带取样、插值与中国剩余重建，和六阶前缀及八阶原表一致。第八阶的 11 个素数之积为 220 位，整数界为 203 位。逐行转移核对了各向同性表中的 380 个位置，其中 323 个与面积 46 以内的数据一致，57 个超过其范围。另有 133 个大面积公式比较，允许重叠。两种张量扫描分别与相应阶数的条带结果一致。带计数计算在两个样本中复现了三个物理量的有理区间端点，共用了最后的变换及尾界。

分方向极点的五项测试通过。[极点报告](output/checks/axis_poles.json)核对到十一阶，模 65521 的 143 个普通首项与模 1000003 的 21 个例外首项都与条带插值一致且非零。另在模 1000003、X = 5 下核对了各阶最大公因式。这些有限域取值只检验计算。条带程序使用 NumPy，阶数限于 1 至 14，素数模须大于阶数的两倍且不超过 2000003，插值还需要足够多的不同正则点。

极点及大面积系数的七项测试通过。[核对报告](output/checks/high_area.json)记录了 36 个极点乘子、324 个反演形状计数、792 个压强形状计数、55 个对数矩形系数与 274 组合并方向的比较。已存两表分别覆盖 90 个压强位置与 76 个反演位置。第一万阶仅计算反演多项式的最高两项。

从远端独立检出 `91e4bc1` 后通过两份编译、记录对照、八项外场测试及分方向报告重建。英文 218 页与中文 210 页渲染一致，共有 778 个标签和 50 条参考文献。

从远端独立检出 `a3bedfd` 后通过两份编译、记录对照、七项系数测试与大面积报告重建。英文 227 页与中文 219 页渲染一致，共有 817 个标签和 52 条参考文献。

从远端独立检出 `e3df47e` 后通过两份编译、记录对照、五项极点测试和 164 个首项复算。英文 238 页与中文 229 页逐页渲染一致，共有 846 个标签和 53 条参考文献。

独立检出 `c7e70e6` 后通过两份编译、记录对照、十二项测试及八阶分方向整表重建。英文 243 页与中文 234 页逐页渲染一致，共有 864 个标签和 53 条参考文献。

独立检出 `86afaa4` 后通过两份编译、记录对照、七项测试、九阶环表重建与场区间复算。英文 256 页和中文 247 页逐页渲染一致，两版共有 912 个标签和 56 条参考文献。

独立检出 `1b76f69` 后通过两份编译、记录对照、十一项测试、450 个位置的代换比较和七阶扫描。英文 261 页与中文 252 页逐页渲染一致，共有 928 个标签和 56 条参考文献。

独立检出 `23f59f4` 后通过对照表、两份编译、七项测试及系数与余项比较。英文 263 页与中文 255 页逐页渲染一致，两版共有 935 个标签及 59 条文献。

自旋对易子与极点的三项测试通过。精确场数最短路核对了 50 个最小值。模 1000003 的十二阶表从完整分母逐字节重建，前九阶另与整数表核对。205 组三元组的整分圆因子检验均达到上界，其中十组另核对最高阶系数。独立的 Taylor 递推在两个素域共检验 16 组本原根。有限核验不代替任意阶证明。

独立检出 `943aa83` 后通过两版编译、对照表、三项自旋测试、205 组极点及十组最高阶系数核验。英文 273 页与中文 263 页逐页渲染一致，两版共有 958 个标签及 62 条文献。

四阶场导数另有 15 个带符号的端点振幅逐项匹配。最大条带高 14，用 16384 个状态算至 31 阶，核对范围仅为所列端点。

独立检出 `410e9fa` 后通过两份编译、对照表、三项自旋测试和 15 项带符号振幅核验。英文 280 页与中文 269 页逐页渲染一致，976 个标签和 63 条文献相符。

物理响应的四项测试通过。四个矩形的整数运算重新生成 26 个有理函数，文件逐字节一致。另用原论文 PDF 逐项比较了 26 个二阶响应系数与 24 个四阶响应系数，包含常数项。分层维数表给出加入指定数据后的条件上界。

独立检出 `2526b75` 后通过双语编译、对照表、四项物理响应测试、精确约分及维数计数。英文 285 页、中文 274 页逐页渲染一致，两版共有 991 个标签及 65 条文献。

分段公式的 30 组局部比较、40 组不均匀场与键权比较、63 个带符号的环振幅核验均通过。高度 13、14 的后一项只取键次数不超过 22 的情形。

独立检出 `38f6aa2` 后通过双语编译、对照表、30 组分段检验、40 组独立赋权检验和 63 个环振幅比较。英文 293 页、中文 282 页逐页渲染一致，共有 1013 个标签及 65 条文献。

十阶场导数以内的方向响应由两次矩形计算重建到横向 48 阶。两次所得 55 个分式相同，与低阶表重叠的 22 行整数交叉相乘一致。51 组首项未约分，模 65521 的 116 个最高阶值和两表合并后六组的八个下一阶值均一致。另在 15 组参数下直接算有限条带，126 个最高阶值和 55 个下一阶值相符，后者有 35 个非零。见[复算附录](paper/appendices/resonance.tex)。

独立检出 `11c7e87` 后通过双语编译、对照表、55 个分式重建、空位及有限条带核验。英文 303 页、中文 290 页逐页渲染一致，共有 1033 个标签及 65 条文献。

完整环场部分使用 NumPy。从真空特征值生成的[模 65521 表](data/polar12mod.json)逐字节相同。九阶内整数表取模一致，352 个最高阶及 264 个下一阶值相符。最大 31 乘 12 的开边矩形独立给出 317 项输入，重建的 3102 个分子条目含零项全部一致。快速选项 `--from-table` 从目标表提取输入。另核验了输入数、渐近比值区间、七行条件维数界及 174 个精确系数。面积公式提供其中 38 项输入，此项检验的其余 279 项取自表。见[复算附录](paper/appendices/polar.tex)。

独立检出 `9904289` 后通过双语编译、对照表、原有选取规则测试、两种模重建、面积比较、有理积分包围及条件维数计数。英文 313 页、中文 300 页逐页渲染一致，共有 1055 个标签及 65 条文献。

[零场输入整数计算](paper/appendices/zero.tex)只用标准库，两种方盒算法均在恢复结束后读取参考表。多响应法核验目标阶数 1 至 5，最高一组在 9 乘 9 方盒以 25 项输入恢复了 35 个系数位置。单响应法核验 1 至 3，最高一组使用 1548 阶导数，内部精度 171525 位。另用 46 个已知多项式生成测试输入，只验证固定辅助耦合的整数解码。无限平面误差与 Borel 积分由正文论证。程序还核对 N = 19 的取整反例。

独立检出 `a52c9f1` 后通过双语编译、对照表及两种零场方盒恢复的全部列明算例。英文 324 页、中文 311 页逐页渲染一致，共有 1093 个标签及 65 条文献。

[角矩阵两端核验](paper/appendices/reproducibility.tex)中，逐点扫描与直接枚举一致至边长四。边长 15 的低温切口核验了 450 条键的平均系数，两种高温切口的最大径向系数均为 26/27。模 101 的幂检查四组参数及边长一至七，低温原始矩阵与两种高温基底各 1016 次主元比较均相符。[复温度圆盘的有理界](paper/appendices/contours.tex)使用长度至 240 的整数游走数及其后的解析尾界，六个有理不等式全部通过。程序还以精确几何矩算出 45 个截断界，显示时才取小数近似。

独立检出 `0a5fe6a` 后，双语编译和三项温度端点核验通过。两个版本的 1112 个标签、65 条参考文献相同。英文 332 页、中文 319 页逐页渲染与提交版本一致。

[局部相位及循环拼接](paper/appendices/cone.tex)的三个 14 点枚举均通过实条件比较、16 个中心复权重的重建和两项范数检查。单片至四片共 36 个有理值的自旋和与矩阵迹相符。另以 46 阶系数和严格余项核对压强及磁化的十进制区间端点。

[温度展开](paper/sections/thermal_sweep.tex)在小矩形上通过 54 组有理数全枚举核对。取低温负自旋活度或高温独立位均值为 2/7，模 1000003 分别核对至 17、23 阶，最后一项为 544756、671984，最大保留维数为七、五。四阶有理系数分别为 -138/2401、171312/5764801。

独立检出 `5a2016f` 后通过双语编译、对照表、相位和循环迹检查。两版的 1141 个标签和 71 条文献相同。英文 343 页和中文 329 页的渲染逐页一致。

[条带压强和磁化](paper/sections/strip_gap.tex)的六项测试通过，另复跑了宽度 12、9 的两个例子，压强区间宽度分别至多为 $3.80641\,10^{-11}$ 和 $0.000436974$。参数 `--z` 表示正文的负自旋活度。磁化插值计入单侧余项。

在 `1dfdd1c` 另行检出后，双语编译、对照表、两版的 1149 个标签及 71 条文献比对、温度展开三条命令及默认七阶检查均通过。英文 345 页、中文 331 页逐页渲染一致。

在 `f0aca0d` 另行检出后，对照表、编译、编号、相邻条带各命令均通过。两版的 1160 个标签及 74 条文献一致，英文 349 页、中文 335 页逐页渲染与仓库版相同。

两端温度展开的八项测试通过。环面和零点检查需要 NumPy。两种计数在至十二阶的六个截断上一致。二十阶的 625 个非零项可恢复含零项的 440 个活度系数和 210 个热端系数，与从压强表独立得到的数据全部一致。四组有理点上的十阶 Taylor 区间均严格包含条带区间。弱场例中宽 12 与 11 的条带压强界落在 0.93590759 与 0.93621370 之间。六组不等阶及等阶宽度界均通过有理数比较。数值求根仅作诊断，圆盘性质的证明见正文。

另行检出 `7f4c572` 后，双语编译、对照表、1199 个标签及 77 条文献比对、两端温度展开命令和六组宽度上界检验均通过。英文 362 页、中文 348 页逐页渲染与提交版本一致。

四个边界原子的三项测试通过。用有理数核对分解和端点比，以独立的 52 项求和包围虚场递推值。十阶的四组计算见[证明章节](paper/sections/four_anchors.tex)。[全域误差](paper/sections/uniform_field.tex)为解析估计，已分别处理求积与截断。

独立检出 `c8a7be0` 后，对照表、编译、四点测试与区间算例通过。两版 1215 个标签及 78 条文献相符，英文 368 页、中文 353 页逐页渲染与提交版相同。

跨场计算的两个输入表均从头重算，零场和各 15 行完全一致。九项测试通过。八组核不等式在连续支撑上核验。四份精确矩见证的凹性检验分别用了 27、17、15、28 个末段。默认核验只依赖 Python 标准库。可选的 NumPy 伪逆复现了相同区间，NumPy 1.26.4 和 HiGHS 1.16.1 的独立搜索复现了两份乘子和两份见证的 JSON 数据。[算术报告](output/checks/field_constraints.json)和[证明](paper/sections/moment_witness.tex)列出比较范围。

低温矩的四项测试通过。闭游走递推与直接计数至长度 24 一致，两项含尾上界为 0.09210447794 和 0.05785880593。五个充分阶数为 7、17、36、289 和 1900，增加两个辅助场后相应算例为 29。这些数字检验充分条件。本节直接计算的是 K = h = log 2 的二十阶插值，压强和磁化区间宽度分别小于 4.62 × 10⁻²⁴ 和 1.93 × 10⁻²³。

[倍温偏差核验](paper/appendices/dyadic.tex)的五项测试通过，含 mpmath 数值对照及较低精度的符号核验。宽度九和八、精度参数 62 的有理核验复现[全部 100 个区间](output/checks/dyadic.json)。含尾项的自旋偏差介于 0.00096374 与 0.00096516 之间，边偏差介于 −0.00122828 与 −0.00122698 之间。另一组温度点在耦合为零处给出负导数，绝对值介于 0.000165 与 0.000166 之间。

独立检出 `d9f28bd` 后，对照表、双语编译、九项测试和多场证书通过。两组各 15 行均复现，HiGHS 1.16.1 与 NumPy 1.26.4 重算的四份搜索数据经 JSON 规范化后相同。两版 1238 个标签、79 条文献相符。英文 377 页和中文 361 页逐页渲染相同。

独立检出 `eb844f0` 后，对照表、双语编译、有序矩四项测试及二十阶计算通过。两版 1251 个标签、81 条文献相符。英文 381 页和中文 366 页逐页渲染相同。

[子格三点检验](paper/sections/decimation.tex)的有理核算通过。绝对秩和为 1/2 时曲率上界小于 10.994，零场二阶差分下界为 0.000201552525，三点最大误差下界超过 0.000003413。[探测程序](scripts/test_pressure_probe.py)三项浮点核对通过，包括 16 点环面的尺寸、三点链全部 8192 种符号及角度区域、16 点环面上的分块接受率和镜像似然比。没有数值优化有限拷贝谱值。

独立检出 `703af31` 后，对照表、双语编译、倍温五项测试、区间核验和两条宽度九的命令通过。两版 1268 个标签、83 条文献相符。英文 387 页和中文 371 页逐页渲染相同。

[局部二元码](paper/appendices/local_codes.tex)的八项码测试和六项角度测试通过。对 64 种方向和位移组合做二元消元，在两点图上穷举 4096 个象限，得到条件概率 17/178，两个取商算例也通过。公共因子的求积使用 mpmath，角度构造的有限概率对照使用浮点数。[数据文件](output/checks/local_code.json)包含 14 个区间及两侧各自的负自旋概率、成功率和联合概率包围。整数逐行求和搭配有理对数、二进制向外舍入，复现全部区间。用十进制对数向外取整也得到相同显示值。半径六全正边界下的 292725120 和 24632216210 是展开前的非均匀硬币数，由递归计算。

独立检出 `2d35965` 后，对照表、双语编译、子格有理核验和三项探测测试通过。两版 1282 个标签、83 条文献相符。英文 392 页和中文 376 页逐页渲染相同。

[四点和压强核验](paper/appendices/four_spin.tex)中，双副本四项测试和压强比较三项测试通过。[报告](output/checks/four_spin.json)精确比较 16 组级数、四行协方差响应、27 个三键路径乘积及九点环面上的环计数。行列式核验中零场指数取有理数一，保证负次幂仍是有理数。六组压强近似用 mpmath 十进制 42 位及 65 位工作精度比较，15 位有效数字与较高精度结果的相对误差小于 6e-15。归档近似值复算允许 1e-13 相对误差。只有宽度七条带端点使用定向包围，样例间的数值排序不外推。

独立检出 `9d3bd2a` 后，对照表、双语编译、14 项局部测试及局部概率命令通过。两版 1296 个标签、84 条文献相符。英文 399 页和中文 383 页逐页渲染相同。

独立检出 `65fe185` 后，双语编译、对照表、七项测试、两个示例程序及四点报告复算通过。两版 1327 个标签、86 条文献相符。英文 410 页和中文 393 页逐页渲染相同。

[边界响应和临界振幅](paper/appendices/screening.tex)的六项测试通过，涵盖格路径分离、删点图、方盒比较、连续极限归一化和链上的压强求积。[报告](output/checks/screening.json)精确比较两个 65536 段有理和、[振幅证书](paper/sections/amplitude_bounds.tex)向外取整的整数端点、半径一至四的两种方盒均值及各截断区间。截断误差以同一自由方盒为基准。两种斜率的 14 组边界估计用 76 位十进制工作精度作数值求积，复算相对容差为 1e-18。

独立检出 `2745113` 后，双语编译、对照表、六项测试、振幅和边界程序及证书复算通过。两版 1372 个标签、90 条文献相符。英文 425 页和中文 407 页逐页渲染一致。

[平面核与圆柱谱](paper/appendices/plane_kernel.tex)的两套测试在 NumPy 1.26.4 下各通过三项。九点路径上枚举全部 256 个子集，在另一个参数处逐一核对 256 个配对 Pfaffian 和两个符号平均。空路径另测。宽度六时，三个迭代结果与直接对角化的绝对差均小于 1e-11。[数值报告](output/checks/plane_kernel.json)包括九组傅里叶网格、六组符号平均、27 个圆柱谱及 23 组差分。复算绝对容差对前三类取 1e-10，对相减得到的两项统计量取 0.002。这些容差只用于核对有限计算。

独立检出 `177bec1` 后，双语编译、对照表、两套各三项测试、三个示例程序及平面核报告复算通过。两版 1404 个标签、98 条文献相符。英文 434 页和中文 417 页逐页渲染一致。

[稀释场的四项测试](paper/appendices/thinning.tex)通过。环面上用步长 1e-5 的中心差分比较四个偏导数，并检查 27 组参数的不等式。平面上核对三种温度和四种抽样概率设置，另对四个分散位置的 16 个子集枚举。[报告](output/checks/thinning.json)逐一比较三种强度下的精确磁化分数和压强区间。八组平面二阶矩用两种算法按 1e-12 相对容差比较，重算时对存档值按 1e-11 绝对容差比较。

独立检出 `8f81bae` 后，双语编译、对照表、稀释与抽样的四项测试、两份示例和稀释报告复算通过。两版 1425 个标签、99 条文献相符。英文 442 页和中文 424 页逐页渲染一致。

[共享符号与分块投影](paper/appendices/sign_codes.tex)的四项测试通过。三组参数分别取一行和两行矩阵，用 1e-11 相对容差比较均值和方差，每种设置另取七个矩阵直接求和，用 1e-11 绝对容差比较。其余测试核对双层求和、块内条件约束与径向积分。[复算报告](output/checks/sign_codes.json)按整数枚举六点上的 4096 个两行矩阵，三个数组与浮点计算的差均在 1e-12 内。单键上界和宽十条带用有理区间，孤子质量相关数值依赖[另加的假设](DEPENDENCIES.md)。

独立检出 `7cd3b86` 后，双语编译、对照表、四项符号和分块测试、两个示例及完整报告复算通过。两版 1460 个标签、105 条文献相符。英文 453 页和中文 435 页逐页渲染一致。

[四层旋转](paper/appendices/rotations.tex)的三项测试通过。测试涵盖六个非均匀场自由盒、三种偏置下的单位圆零点数值、六乘六环面四阶系数、首个 Schur 参数和条带区间比较。[复算报告](output/checks/rotations.json)对四乘三自由盒的 64 个符号代表核对了整数行列式与 Clifford 平方，并将变换后的 832 个有理系数与自旋枚举逐项比较。压强界使用基准积分的 120 项、九个尺度和一至四阶局部数据，三个活度下的区间均逐阶嵌套。宽十二圆柱和浮点积分仅作数值对照。

独立检出 `591e957` 后，双语编译、对照表、三项旋转测试、三个示例及精确报告复算通过。两版 1483 个标签、108 条文献相符。英文 463 页和中文 444 页逐页渲染一致。

[中点与二维行列式](paper/appendices/midpoint.tex)的两组各五项测试通过。独立行组包括变换、环面枚举、绕行项、圆柱幂迭代和条带比较。二维组包括复偏置椭圆、物理端点、虚附加场下的插值圆盘、直接换行和零偏置的前两阶及基准值。磁化中心差分步长为 1e-5，绝对容差为 2e-9。[报告](output/checks/midpoint.json)精确核对四组有理绕行系数及二乘四圆柱的 6561 种赋值，八次降阶比值均小于 544/1000。十二阶行展开和 32 乘 32 动量网格示例按 1e-12 绝对容差重算。截断估值未计入舍入和求积误差。

独立检出 `0adc7e0` 后，双语编译、对照表、两组各五项测试、两个中点示例及报告复算通过。两版 1525 个标签、113 条文献相符。英文 478 页和中文 459 页逐页渲染一致。

[错位矩形](paper/appendices/bricks.tex)的两组各六项测试通过，覆盖逐边变换、环面枚举、切线唯一选择、开放矩形的有理数核对、端口、角点计数、逆矩阵、三色与跨列标签、数值级数和区间。[报告](output/checks/bricks.json)逐项比较了十四对整数系数。两组成对法有理区间在十进制显示前都包含独立的宽六条带区间。浮点示例比较容差为 1e-12，未实现通用代数数域，复杂度由正文证明。

独立检出 `40fbf74` 后，两版编译、对照表、两组各六项测试、路径示例、区间程序和分块报告复算通过。两版 1555 个标签与 115 条文献相符，英文 489 页和中文 468 页逐页渲染一致。

[旋转与链](paper/appendices/markov_rows.tex)的五项旋转、七项链和四项方向测试通过。三组参数下 65,536 个自旋构型与 1,296 种路径赋值的精确和及均值相符。另验链权、复圆盘采样、首阶与独立行极限、稠密矩阵、两种差分及方向优化。宽三到六与宽十二的谱比较属数值检查。[报告](output/checks/markov.json)含十阶的 305 个面积加权段数项，合并后 75 个各向同性项与独立算法相符。两种参数下二项卷积和导数递推一致。七组压强和磁化区间在舍入前都包含相应条带界。双向小阶程序采用逐行扫描，渐近切线算法见正文证明。

对照表程序检查 299 个编号的完整性、摘要格式、记录间链接、稿件标签和对照表的一致性。没有原件时，仅凭摘要不能复验原件。程序成功运行只说明通过了所列的有限检查。所有数学证明均供独立复核。
