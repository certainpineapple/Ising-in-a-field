# Verification and reproduction

Run commands from the repository root using Python 3.10 or newer. Some manuscript checks also use mpmath and SymPy. The checks below used Python 3.12.10, NumPy 1.26.4, mpmath 1.3.0 and SymPy 1.14.0. Leave Python assertions enabled.

```sh
python -m pip install numpy mpmath sympy
python -B scripts/verify.py
python -B scripts/verify.py --strips both
```

The first verification command replays the finite checks using the stored pressure polynomials. The second also reconstructs the input at degrees 36 and 46 with distinct strip widths. Use `--strips 36` or `--strips 46` for a single reconstruction. Additional manuscript checks have separate commands below. The degree-46 computation is the most expensive step. Generated comparison files go into a temporary directory.

## Computational proof in the chain paper

1. [The strip recursion](scripts/strip_shanks.py) generates the polynomials $d_j(Y)=j[X^j]\big(p-2K-h\big)$ with $X=e^{-2h}$ and $Y=e^{-4K}$. The independent runs with strip parameters 17 and 22 agreed with [the integer table](data/pressure46.json) through orders 36 and 46, respectively. The two runs use the same algorithm. The finite coefficient identities and digit bounds are proved in the paper.
2. [The verifier](scripts/check_chains.py) reconstructs 47 even-length area tables through length 96 and verifies the [trial radii](data/contour_tail.json) by integer inequalities. The infinite tail uses the estimates in the paper. The lower bound on $-g'/q^4$ from the degree-36 test exceeds 0.281168. The paper uses 0.28.
3. The high-temperature test builds normalized moments directly from the same pressure table. The three determinant polynomials have degrees 30, 210 and 506. The logarithmic moment test gives a lower bound above $5.33\times10^{-9}$ for the left endpoint gap and above $9.36\times10^{-5}$ for its derivative over 64 subintervals.
4. The verifier recomputes and compares [the certificate](data/checks.json), including integer polynomials and rational coefficients. The optional floating-point search for trial radii has no role in verification. Displayed rounded bounds use directed rounding.

## Other finite checks

| Manuscript | Code | Observed agreement |
| --- | --- | --- |
| Periodic zeros | [Tori](scripts/torus.py) and [complex fields](scripts/complex_field_check.py) | Direct counts and cyclic recursion on sides 3 and 4, moment tests through order 12, three 14-site checks of pinned marginal reconstruction |
| Mixed derivatives | [Near-square band](scripts/check_mixed.py) | 21 coefficients through half-perimeter 12 against the partition and theta products |
| Two matrices | [Corner and row contractions](scripts/check_matrices.py) | Cut marginals and modular pivots through side 8, direct spin sums through side 4, 24 cone sums, alternating pair contractions at lengths 2, 4 and 6 |

These computations test selected identities. The thermodynamic limits, differential independence and optimal-error statements require the proofs in the papers. There is no formal proof checker in this repository.

## Rebuilding the papers

Use XeLaTeX and BibTeX with the packages listed in [the preamble](paper/preamble.tex). The fonts are TeX Gyre Termes and Heros and Noto Serif and Sans CJK SC, with Windows font fallbacks. Run the full build or pass the name of any article directory under `paper`.

```sh
python -B scripts/build.py
python -B scripts/build.py edge
```

The [build script](scripts/build.py) compiles each edition in a clean directory and compares the numbered labels and bibliography entries in both languages. It stops on unresolved references, missing glyphs and overfull boxes. The [PDFs](output/pdf) are replaced by the local build. Fonts and TeX versions may affect pagination. Binary files may differ because of metadata.

| Article | Matching labels | Matching citations |
| --- | --- | --- |
| matrices | 98 | 10 |
| edge | 27 | 15 |
| chains | 67 | 8 |
| mixed | 8 | 6 |
| positive | 93 | 9 |
| paths | 82 | 24 |
| blocks | 80 | 18 |
| axial | 52 | 14 |
| sampling | 61 | 15 |
| spectral | 81 | 15 |
| uniform | 109 | 20 |
| reconstruction | 69 | 5 |
| endpoints | 82 | 17 |
| directional | 109 | 5 |
| poles | 118 | 7 |
| responses | 126 | 13 |
| corners | 261 | 15 |
| diagonal | 50 | 6 |
| layers | 54 | 8 |
| window | 33 | 10 |
| windings | 17 | 8 |
| purity | 39 | 17 |
| branches | 38 | 14 |
| bessel | 26 | 7 |
| renewal | 60 | 12 |
| magnetic | 44 | 7 |
| bands | 75 | 14 |
| halfstep | 41 | 10 |
| dispersion | 33 | 3 |
| filters | 58 | 15 |
| profiles | 36 | 11 |
| quadratic | 28 | 7 |
| threshold | 32 | 3 |
| hankel | 46 | 5 |
| screen | 48 | 13 |
| heat | 42 | 11 |
| crossover | 48 | 10 |
| disk | 38 | 7 |
| fisher | 44 | 11 |
| carpets | 69 | 19 |

## Further checks by paper

### Strong-field coefficients

Compare 4,371 Bernstein coefficients through order 46, the local recursion and its integral form through order 5, 104 finite graph derivatives, and the two pairs of printed torus intervals.

~~~sh
python -B scripts/check_positive.py
~~~

### Paths and finite-size effects

Five tests compare spin sums with component identities, shortest paths, the bond inequality and the Bethe loop weights. The optional cylinder power iteration is a floating-point illustration.

~~~sh
python -B scripts/check_paths.py
~~~

### Stable expansions and sparse cuts

The 28 tests cover staggered rectangles, joint activations, degree accounting, rotations, chain normalizations and directional cylinder estimates. Run this command from the repository root.

~~~sh
python -B -m unittest discover -s scripts -p "test_brick_series.py"
python -B -m unittest discover -s scripts -p "test_junction*.py"
python -B -m unittest discover -s scripts -p "test_markov_rows.py"
python -B -m unittest discover -s scripts -p "test_directional_mass.py"
~~~

### Interpolation and moments

Thirteen tests check cylinder widths, power series, row modes, the low-temperature contour counts and the finite information comparison. The order-20 example uses directed rounding. The sufficient orders up to 1900 are checked by inequalities. The implementation uses enumeration or ordinary transfers, and the sparse approximation bound is analytical.

~~~sh
python -B -m unittest discover -s scripts -p "test_axial*.py"
python -B -m unittest discover -s scripts -p "test_ordered_moments.py"
python -B scripts/ordered_moments.py --evaluate
~~~

### Dilution and coupled layers

Eight tests use NumPy and mpmath. They compare marked samples, orthogonal projections, spin sums on a free rectangle and pair covariances and integrals. Decimal estimates using a closed plasma formula are conditional.

~~~sh
python -m pip install numpy mpmath
python -B scripts/random_pins.py
python -B scripts/block_projection.py
python -B -m unittest discover -s scripts -p test_random_pins.py
python -B -m unittest discover -s scripts -p test_sparse_angle.py
python -B -m unittest discover -s scripts -p test_shared_sign_codes.py
python -B -m unittest discover -s scripts -p test_block_projection.py
~~~

### Matching roots and spectral moments

The inverse series is rebuilt from the 46 pressure coefficients. Integer checks compare independently counted walks through order nine and replay a 23 by 23 determinant and finite memory bounds with 248 and 6,314 types. The spectrum check integrates the bounding rational functions with outward rounding. The three JSON reports under `output/checks` accompany the scripts. Fourteen unit tests also cover small graphs, exact quadrature and singular inputs.

~~~sh
python -B scripts/pressure_inverse.py --check
python -B scripts/check_matching.py
python -B scripts/check_walks.py
python -B scripts/check_spectrum.py
python -B -m unittest discover -s scripts -p test_matching.py
python -B -m unittest discover -s scripts -p test_walks.py
python -B -m unittest discover -s scripts -p test_spectrum.py
~~~

### Plus boundaries and uniform approximation

The cut test shows why a restriction on layer transitions is needed. Small rectangles check the corrected contraction. The two table conversions agree through degree 46 and the local recursion reconstructs 91 entries independently. Rational arithmetic checks three critical approximants. The noncritical order calculation gives sufficient orders only.

~~~sh
python -B -m unittest discover -s scripts -p "test_cut.py"
python -B -m unittest discover -s scripts -p "test_uniform.py"
python -B scripts/local_table.py --n 6 --check
python -B scripts/critical_signs.py
python -B scripts/critical_series.py --modes 6 --field 0.01
python -B scripts/field_filter.py --q 2/5
python -B scripts/field_filter.py --q 3/5
~~~

### Zero-field reconstruction

Two integer routines compute from plus-boundary boxes before reading the pressure coefficients for comparison. They recover five polynomials using 25 inputs or three using a single high-order derivative at a different coupling. The separate order 46 test supplies known data to the decoder. The wall bounds use rational sums and explicit infinite tails.

~~~sh
python -B scripts/zero_recover.py --order 5
python -B scripts/zero_one.py --order 3
python -B scripts/wall_analytic.py
~~~

### Corner spectra and temperature expansions

Pivot tests use particular modular substitutions. The gluing checks use direct spin counts. The thermal sweeps use rational small boxes and two modular evaluations, through low order 17 and high order 23. The last command reconstructs the low-temperature rows from finite rectangles and checks six pairs of interval widths.

~~~sh
python -B scripts/wall_corner.py
python -B scripts/bond_corner.py
python -B scripts/cone_check.py
python -B scripts/thermal_sweep.py --mode wall --order 17 --small
python -B scripts/thermal_sweep.py --mode bond --order 23
python -B scripts/check_temperature_examples.py
~~~

### Directional series

The symbolic strip calculation includes the fourth reduced numerator. Shape counts and rectangle interpolation check the two large-area formulas. The tests also compare the direct and inverse interval methods.

~~~sh
python -B scripts/check_directional.py
python -B scripts/check_high_area.py
python -B -m unittest discover -s scripts -p "test_rod*.py"
~~~

### Two directional denominators

The first two commands regenerate both integer tables from the strip transfers and compare them with the deposited coefficients. Further checks compare principal parts, evaluate physical intervals, count numerator constraints and compare the change of variables through 450 coefficients. The last column of the dimension calculation is an upper bound.

~~~sh
python -B scripts/axis_recurrence.py --n 8 --check
python -B scripts/loop_core.py --check
python -B scripts/check_axis_poles.py
python -B scripts/check_loop.py
python -B scripts/axis_boxes.py
python -B scripts/axis_sweep.py --n 6 --correct
python -B scripts/axis_field.py --check
python -B scripts/loop_sweep.py --n 7
python -B scripts/numerator_freedom.py
python -B scripts/loop_bridge.py
python -B -m unittest discover -s scripts -p "test_axis*.py"
python -B -m unittest discover -s scripts -p "test_loop*.py"
~~~

### Field responses

Run these commands from the repository root. Three rebuilds write to the ignored build directory and compare bytes with the deposited tables. The remaining checks include signed amplitudes, pole cancellations and count bounds. The unit tests check the hashes of 26 and 24 isotropic coefficients. For a direct comparison using pdftotext, `python -B scripts/check_spin_reference.py <path-to-hep-lat-0204007v1.pdf>` takes a local copy of the paper by Butera and Comi.

~~~sh
python -B -m unittest discover -s scripts -p "test_spin*.py"
python -B scripts/spin_cost.py --lie 11 --build 12 --check
python -B scripts/spin_physical.py --build 12 --check
python -B scripts/spin_filter.py
python -B scripts/spin_refine.py
python -B scripts/spin_even_check.py
python -B scripts/resonance_chain.py
python -B scripts/resonance_check.py
python -B scripts/resonance_response.py --build 10 --check
python -B scripts/resonance_gap.py
python -B scripts/resonance_scale.py
~~~

### Corner equations and boundary probabilities

The first command reconstructs the complete order 47 pressure and order 23 boundary tables in prime fields. The next checks cover small matrices, rational intervals, the two boundary rays and the angular recursion. The comparison with an order 46 polynomial table stops at 46. The operator classification requires dense range and is proved analytically.

~~~sh
python -B scripts/check_corner_tables.py
python -B -m unittest discover -s scripts -p "test_corner*.py"
python -B scripts/check_activity.py
python -B scripts/check_step.py
python -B scripts/corner_series.py --t 6 --check
python -B scripts/corner_series.py --leading --t 12 --check
python -B scripts/corner_scalar.py --check
python -B scripts/corner_words.py --k 5 --crt --check
python -B scripts/corner_values.py
python -B scripts/corner_boundary.py --file data/corner_boundary23.json --check
python -B scripts/corner_root.py
~~~

### Diagonal strips and endpoint data

The degree 46 correction with shortest length 21 can be compared with the separate length 22 calculation in the main verification script. The next two calculations verify the endpoint method at two rational temperatures. The saved integers in data/return46_half.json and data/return46_two_thirds.json are the coefficients multiplied by the corresponding denominator to twice the order. The determinant checks use a single prime. The last commands use rational intervals. The last two test suites include a direct Boolean expansion at every momentum in four small finite fields and an interval check of the cylinder calculation.

~~~sh
python -B scripts/strip_defect.py 21 build/defect46.json --compare data/pressure46.json
python -B scripts/end_return.py 46 1/2 --compare data/pressure46.json --out build/return46_half.json
python -B scripts/end_return.py 46 2/3 --compare data/pressure46.json --out build/return46_two_thirds.json
python -B scripts/light_pencil.py 9 2 4 1/2 --table data/pressure46.json
python -B scripts/light_pencil.py 7 3 2 1/4 --table data/pressure46.json
python -B scripts/light_pencil.py 5 2 1 1/2 --open --table data/pressure46.json
python -B scripts/light_pencil.py 5 2 3 1/3 --Y2 2/5 --open
python -B scripts/spectrum_products.py 10 1 3 1/4 1/3 --places 22
python -B scripts/strip_real.py 2 13 1/4 1/12 --k 32 --bits 240
python -B scripts/strip_real.py 5 10 2/3 1/12 --k 32 --bits 240
python -B scripts/pressure_hankel.py 1 1/4 1/12 --compare data/pressure46.json --bits 142 --places 24
python -B -m unittest discover -s scripts -p "test_strip_series.py"
python -B -m unittest discover -s scripts -p "test_pair_transfer.py"
~~~

### Algebraic layers of cylinder pressures

The first command regenerates both tables from local conditional probabilities and width-six input. Compare the JSON objects with `data/family32.json` and `data/family_numerators.json`. The inverse coefficient check uses the tracked tables. The 17 tests include a rational cylinder expansion and a separate cyclic projection using up to three sites. The additional length checks in the first command share the polynomial generator.

~~~sh
python -B scripts/layer_family.py 4 build/family32.json build/family_numerators.json --workers 4
python -B -c "import json,pathlib; assert all(json.loads(pathlib.Path('build',n).read_text())==json.loads(pathlib.Path('data',n).read_text()) for n in ('family32.json','family_numerators.json'))"
python -B scripts/family_closed.py
python -B scripts/test_layers.py
~~~

### Square of periods and magnetic polynomials

The commands share one width-ten input. They check the corner correction through degree 36 and solve the full square systems through 37, 38, 39 and 41. The last uses five layers, with an independent check inside the square through order 21. The magnetic CSV contains rows 27 to 45 computed from the open-strip data. The hard-square calculation checks only their highest coefficients. Optional `--chan` takes Chan’s original 92-term file. To replicate the appendix digest, transcribe each vector in descending powers as comma-separated signed decimal integers, omitting positive signs and spaces, with LF after each of the 29 rows. The test compares the digest after subtracting the stored differences from the computed coefficients.

~~~sh
python -B scripts/test_window.py
python -B scripts/box_strips.py 10 41 build/box41.json
python -B scripts/correct_front.py 10 build/square36.json --input build/box41.json --compare data/pressure46.json
python -B scripts/pole_table.py 10 build/box41.json build/square37.json --workers 3 --check data/pressure46.json
python -B scripts/layer_table.py 10 build/box41.json build/projection19.json build/square38.json --workers 4 --check data/pressure46.json
python -B scripts/family_pressure.py 10 build/box41.json --layers 3 --out build/square39.json --workers 4 --check data/pressure46.json
python -B scripts/family_pressure.py 10 build/box41.json --direct --out build/square41.json --workers 4 --check data/pressure46.json
python -B scripts/magnetic_table.py data/pressure46.json --out build/magnetic27_45.csv
python -B scripts/audit_magnetic.py --D 46 --table data/pressure46.json
~~~

### Winding cancellation

Run the small integer and rational checks, including enumeration on eighteen sites. The last command independently reproduces degrees 1–36 of the plane table using empty and singleton returns on tori. Allow several minutes for width twelve.

~~~sh
python -B -m unittest discover -s scripts -p "test_five_tori.py"
python -B -m unittest discover -s scripts -p "test_projection.py"
python -B -m unittest discover -s scripts -p "test_cover_signs.py"
python -B scripts/check_five_tori.py
python -B scripts/five_tori.py 8 1/2 1/5 --places 26
python -B scripts/five_endpoint.py 12 --table data/pressure46.json
~~~

### Purity and correlation lengths

Run the Taylor coefficient, double-cover, pure-state ratio and plus-strip tests. The example commands use rational Boltzmann factors. A failed test at a particular width is inconclusive.

~~~sh
python -B -m unittest discover -s scripts -p "test_four_sheet.py"
python -B -m unittest discover -s scripts -p "test_*_bounds.py"
python -B scripts/pair_bounds.py 4 1/2 99/100
python -B scripts/doubling_bounds.py 6 2/3 99/100 --places 21
python -B scripts/length_bounds.py 6 2/3 99/100
~~~

### Three-point functions and winding rates

The checks compare the identities for active edges with finite spin sums, enclose both normalized ratios and certify the sign counterexample at width three. The large-width exponent is proved in the paper.

~~~sh
python -B -m unittest discover -s scripts -p "test_branches.py"
python -B scripts/check_five_rates.py
~~~

### Bessel scaling and three spins

Compute coefficients through relative order three on tori and two on the plane. Direct rational enclosures at z = 1 use the same field at both widths. The test suite also checks the offset and first ratio correction.

~~~sh
python -B -m unittest discover -s scripts -p "test_bessel.py"
python -B scripts/bessel_check.py --width 3 4 5 --dual --order 3
python -B scripts/bessel_three.py --width 3 4 5 --order 2
python -B scripts/bessel_check.py --width 3 4 5 --z 1
~~~

### Analyticity and the first transfer band

On a two-row box rational deletion increments reassemble the full deletion ratio. Dense floating-point calculations check the stationary kernel, the momentum sectors and ordinary and shifted traces against independent transfer sums. The low-band separation is an asymptotic theorem.

~~~sh
python -B -m unittest discover -s scripts -p "test_renewal.py"
~~~

### Double currents and the magnetic error

Check conditional moments, the energy covariance identity and finite log derivatives by rational enumeration and transfer. The weak-field cases check counterexamples to extrapolating eventual signs to small widths.

~~~sh
python -B -m unittest discover -s scripts -p "test_ghost.py"
python -B scripts/ghost_check.py
python -B scripts/branch_response.py --width 3 4 5
python -B scripts/branch_response.py --q 2/3 --X 9/10 --width 3 4
python -B scripts/branch_response.py --X 5/6 --width 3 4
~~~

### Transfer levels and tilted cylinders

The tests check the conditional middle row and Fourier inversion numerically, a repeated-root product over the rationals and 21 exact series including the seven vanishing coefficients. Each reference run compares a finite Newton estimate with a separate two-trace interval. Only the radius option computes the direct plane enclosure in Section 27.

~~~sh
python -B -m unittest discover -s scripts -p "test_bands.py"
python -B scripts/helical_bounds.py 5 1/4 1/12 --reference 7 --places 28
python -B scripts/helical_bounds.py 6 1/4 1/3 --reference 8 --places 26
python -B scripts/helical_bounds.py 4 361/400 1/4 --reference 7 --places 32
python -B scripts/helical_bounds.py 5 1/4 1/100 --radius 1/3 --reference 6 --places 30
python -B scripts/helical_bounds.py 3 1/4 1/4 --radius 1/2 --places 9
~~~

### Diagonal half steps and plus strips

Direct spin enumeration checks twisted closures in integer arithmetic. Other tests check the cell geometry, sector rotations and finite plus moments. The rational table encloses finite estimates only.

~~~sh
python -B -m unittest discover -s scripts -p "test_halfstep.py"
python -B scripts/halfstep_ratios.py 1/4 1/3
~~~

### Adjacent-pair dispersion

SymPy checks the projected covariance and the three contributions to the quadratic term. An independent finite matrix pencil gives six exact comparisons over the Gaussian rationals. The mpmath runs reproduce the nine-sector maxima at three parameter choices. Neither finite calculation establishes uniformity in width.

~~~sh
python -B -m unittest discover -s scripts -p "test_dispersion.py"
python -B scripts/dispersion_exact.py
python -B scripts/check_dispersion.py
python -B scripts/check_dispersion.py --power 8
python -B scripts/check_dispersion.py --y 2/3
~~~

### Torus moments and cylinder series

Run 22 tests of the trace, spin and polynomial identities. Compare four radial and mixed enclosures to independent width-nine bounds and reproduce the partial sums and full widths. The final command uses six inverse steps with a long period of 36. All inputs are rational. The reported factors compare interval widths.

~~~sh
python -B -m unittest discover -s scripts -p test_filter.py -q
python -B -m unittest discover -s scripts -p test_joint_moments.py -q
python -B scripts/check_joint_table.py
python -B scripts/pole_series.py 4 1/2 1/12 --places 27
python -B scripts/pole_series.py 3 1/2 3/5 --places 16
python -B scripts/pair_bounds.py 6 1/2 1/12 --places 30
python -B scripts/filter_bounds.py 6 1/2 1/12 --places 30
python -B scripts/filter_bounds.py 6 1/2 1/12 --places 30 --adjacent
python -B scripts/pair_bounds.py 9 1/2 1/3 --places 34
python -B scripts/filter_bounds.py 9 1/2 1/3 --places 34
python -B scripts/joint_moments.py 6 36 1/4 1/12 --places 37 --rounds 6
~~~

### Weighted minors and short strips

All arithmetic in these checks is rational. Run the 15 tests, the prescribed and prefix-selected examples, and the 46-row enclosure of the width-five bias. The last script compares independent width-eight and width-ten results, including signs and containment. Width counts free spins in one column, independently of the number of fixed-end evaluations.

~~~sh
python -B -m unittest discover -s scripts -p test_profiles.py -q
python -B scripts/square_profiles.py 8 2 1 1/2 1/12 --tilted --seed 1 --cap 9 --eps 1/1000000000 --r 6 --step 1/2600 --places 26
python -B scripts/square_profiles.py 8 2 1 1/2 1/3 --tilted --seed 1 --cap 9 --eps 1/100000 --r 5 --step 1/650 --places 24
python -B scripts/square_profiles.py 9 3 1 1/2 1/12 --places 20
python -B scripts/five_correction.py --places 34
python -B scripts/check_profiles.py
~~~

### Quadratic pressure bounds

Recompute six pairs of full widths, check intersection with degree-46 series bounds, and test rejection at a weaker field. Exact rational checks also cover stationarity, the degree schedule and spin reversal.

~~~sh
python -B scripts/check_quadratic.py
python -B scripts/positive_pressure.py 5 1 24 1/2 9/10
python -B scripts/field_series.py 1/4 1/12
~~~

### A moving threshold in cylinder pressure

The local derivative and five-layer Taylor calculation use independent inputs for the linear coefficient. Check the cancellations through fourth order at two lengths, 96 exact comparisons of single-period coefficients and the symbolic displacement of the saddle with SymPy. The last command regenerates both cylinder tables and compares all entries. Finite slopes in the table do not give a radius of validity.

~~~sh
python -B scripts/edge_slope.py
python -B scripts/edge_series.py
python -B scripts/single_diagonal.py
python -B scripts/tilted_threshold.py
python -B scripts/period_inputs.py
~~~

### Hankel estimates and threshold equations

Compare three pairs of pressure and magnetization signs with the plane interval. Check ten finite root intervals, including the absence of denominator zeros on each, and twenty pairs of leading determinant coefficients. The last pressure table uses a single window with L = 9 and q = 144. The finite root intervals do not bound the limiting threshold.

~~~sh
python -B scripts/edge_bracket.py 3 1/4 1/64 --source data/box41.json --order 41 --places 44
python -B scripts/edge_bracket.py 3 2/3 1/64 --source data/box41.json --order 41 --places 44
python -B scripts/edge_bracket.py 3 9/10 1/64 --source data/box41.json --order 41 --places 44
python -B scripts/pressure_detector.py
python -B scripts/detector_verify.py
~~~

### Block comparison and complex bonds

The six tests include component deletion under 32 field sign patterns, a reconstruction with a crossing bond and fixed spins, torus derivatives and numerical cylinder checks. The finite checks test identities. The uniform scale and the four-arm argument require the proofs.

~~~sh
python -B -m unittest discover -s scripts -p test_thermal_checks.py -v
~~~

### Magnetic cutoff of the specific heat

Reproduce the cylinder values for the second thermal derivative and its logarithmic field derivative. The widths 8, 12 and 16 check conventions and do not determine a plane amplitude. The preceding unit tests include the signed torus product.

~~~sh
python -B scripts/thermal_checks.py
~~~

### Thermal responses and crossover pressure

Check the component counts and pair gains on 2,401 labelled tuples, 65 exact difference identities and the zero-field background coefficient by angular integration on both sides of the critical coupling. The last comparison uses high precision floating point.

~~~sh
python -B scripts/scaling_checks.py
~~~

### A zero-free disk at the magnetic scale

Check all 45 two-variable coefficients up to total degree eight, the conditional product identity on disconnected supports of a nine-site ring and the rational induction constants. The ring tests the algebra only.

~~~sh
python -B scripts/subtraction_checks.py
~~~

### Fisher zeros and periodic errors

Compare spin enumeration with cyclic row transfer for sides 3 and 4. Isolate all polynomial roots for $e^{-2H}=1$ and $1/2$ and enclose the nearest distances in Table 1. NumPy gives starting points. Rational inequalities certify the disks and logarithm branches. For sides 3 to 6 check the log coefficients through the first winding term against the plane table. These computations test finite formulas. The uniform constants in the critical-window estimates come from the proofs.

~~~sh
python -B scripts/fisher_checks.py
~~~

### Lattices and carpets

[The paper](output/pdf/carpets-en.pdf) uses two finite calculations in the temperature proof. [The verifier](scripts/check_carpets.py) runs in temporary directories with the [saved records](data/carpets). The default run checks the positive vector by integer inequalities on 290,220 states and recomputes periodic Pfaffian signs through level four. It reads the two larger levels as records. Use `--full` to recompute both, including the 419,722 positive pivot intervals at level six. The optional `--build` flag repeats the floating-point search for the vector with NumPy before the integer test.

~~~sh
python -B scripts/build.py carpets
python -B scripts/check_carpets.py
python -B scripts/check_carpets.py --full
~~~

The same commands for finite checks also cover the cubic pressure and marked correlations, fixed-rule frequencies, 304 comparisons under extension, 1,104 prefix comparisons, 4,832 strip obstructions and 180 junction configurations. The infinite-volume comparison, dual path bound and crossing recursion require the proofs in the manuscript.

## 中文复算说明

- [强场逐项不等式](output/pdf/positive-zh.pdf)　复算有理表、删边递推、有限图导数和两个环面区间。
- [关联与有限尺寸](output/pdf/paths-zh.pdf)　五项测试核对四点偏差、最短路径、单键和环展开。有限宽度谱只能提供数值例子。
- [稳定展开与稀疏切割](output/pdf/blocks-zh.pdf)　28 项测试覆盖分块、旋转、三色标签、链参数及方向界。
- [正交圆柱插值与固定温度矩](output/pdf/axial-zh.pdf)　13 项测试复核端点数据、传播模式、闭步计数及二十阶区间。1900 阶指通过不等式的充分阶数。
- [随机外场与临界双层](output/pdf/sampling-zh.pdf)　八项测试覆盖随机位点、符号平均、双层与成对约束。含气体压强的严格界和依赖其闭式的条件估值分列。
- [匹配根、反演多项式与谱矩](output/pdf/spectral-zh.pdf)　复算 46 阶反演表、23 阶整数主子式、路径证书与有向积分。外部二聚体数据仅核对至第 24 阶。
- [正边界与全实场逼近](output/pdf/uniform-zh.pdf)　核验切口、双向收缩、临界近似式的响应符号和有理数表。充分阶数只作界的计算，双参数轮廓有额外前提。
- [零场响应与活度多项式](output/pdf/reconstruction-zh.pdf)　小盒重建分别复至五阶与三阶。四十六阶只测整数解码，复温度常数采用有理界。
- [角矩阵和温度展开](output/pdf/endpoints-zh.pdf)　核对有限主元、循环拼接、54 个有理矩形枚举及两次模运算，并独立重建低温表，验证六组插值宽度。
- [分方向级数](output/pdf/directional-zh.pdf)　核对有理函数、极点和大面积系数，分别检验直接求和及反演找根。
- [两种展开的最简分母](output/pdf/poles-zh.pdf)　重建八阶及九阶整数表，核对主部、矩形收缩、场区间和两种坐标变换。
- [磁响应的分圆极点](output/pdf/responses-zh.pdf)　重建环展开与场导数表，核对有符号振幅、首项消失后的次高阶及各向同性已知系数。
- [角方程与边界概率](output/pdf/corners-zh.pdf)　第一个命令重建 47 阶压强和 23 阶边界表。其余命令核验小矩阵、区间和递推。无限维三次方程的分类依赖稠密值域，证明见正文。
- [斜条带与端点数据](output/pdf/diagonal-zh.pdf)　最短长度 21 的修正法重建至 46 阶的全表。端点首返法在两种有理温度参数上分别比较 46 个系数。小行列式按素数取模，实场估计用有理区间。补充检验覆盖全正条带的偏差方向、双点间距矩阵及五个圆柱均值。
- [圆柱压强的代数分层](output/pdf/layers-zh.pdf)　用宽六圆柱与局部条件概率重建前五层的全部分子，反向逐项取系数，再以独立循环投影和小圆柱核对。
- [由方窗内的圆柱周期恢复压强](output/pdf/window-zh.pdf)　宽十圆柱输入的角点修正到第 36 阶，五层消元到第 41 阶。磁多项式以第 46 阶开条带表生成，各行最高次项另用硬方格复核。
- [五张同宽环面的绕行抵消与误差界](output/pdf/windings-zh.pdf)　枚举十八点子图，核对宽度三至六的首项。宽度十二的独立首返计算核对第 1 至 36 阶全部温度系数。
- [四副本、有限迹与两个逆关联长度](output/pdf/purity-zh.pdf)　局部矩与四层配分和独立核验。条带协方差和递推界在小图上逐项比较。
- [三点关联与环面组合的误差指数](output/pdf/branches-zh.pdf)　用有限自旋和复核带源恒等式，复算秩二比值与小宽度反例。
- [强场下三自旋关联与绕行修正的贝塞尔极限](output/pdf/bessel-zh.pdf)　分别复算环面与平面系数，直接代入外场包住有限迹比值。
- [关联长度、最低转移能带与有限尺寸修正](output/pdf/renewal-zh.pdf)　精确复算删点增量重组，并核对转移核、动量及平移接缝的迹。
- [双流与环面压强估计的磁响应](output/pdf/magnetic-zh.pdf)　独立复算条件矩、能量协方差和磁化误差比值，并核对小宽度反号例。
- [能级计数与斜周期圆柱](output/pdf/bands-zh.pdf)　核对中间行概率和逐动量反演，精确复算 21 组级数、实场误差及直接区间。
- [斜向半步与全正边界](output/pdf/halfstep-zh.pdf)　核验扭转闭合、单元几何、扇区相位及有限条带读数。
- [相邻对的强场色散](output/pdf/dispersion-zh.pdf)　核对投影协方差，独立检验 6 组精确系数和 27 组有限宽度数值。
- [环面矩与圆柱级数](output/pdf/filters-zh.pdf)　检验 22 项，复算两种部分和、不同校准下的区间全宽和四组径向与混合矩区间。
- [短条带的带权选列](output/pdf/profiles-zh.pdf)　15 项单测。复算指定构型与前缀选列的例子，另用宽八、宽十的两迹法核对区间和五环面的偏差。
- [非零场的正二次型区间](output/pdf/quadratic-zh.pdf)　复算六组全宽、弱场未通过例、正交多项式的驻点、次数选择及反场符号。
- [圆柱压强的移动阈值](output/pdf/threshold-zh.pdf)　局部列与五层展开分别求一次系数。复算四阶消极点、96 组单周期系数、鞍点位移和两份圆柱表。
- [圆柱压强的行列式估计](output/pdf/hankel-zh.pdf)　检查三组短长度符号、十个有限方程根区间和二十组行列式首项。末表共用同一窗口，根区间只针对有限方程。
- [整块比较与复键扰动](output/pdf/screen-zh.pdf)　六项测试含 32 种外场符号的连通分量恒等式、有固定点和跨界键的复权重建、环面导数与有限周长核对。
- [比热截断和混合响应](output/pdf/heat-zh.pdf)　复算三个有限周长的两张表。固定周长后先取零场与先取平面极限不同。
- [高阶热响应与双变量标度极限](output/pdf/crossover-zh.pdf)　对照五元组树分层、差分恒等式和零场背景的两侧数值积分。
- [二次项相减和无零圆盘](output/pdf/disk-zh.pdf)　精确复算配对系数、带缓冲的条件平均重组和归纳常数。
- [Fisher 零点与有限尺寸误差](output/pdf/fisher-zh.pdf)　逐态计数与逐行转移交叉核对，严格包围四组最近零点距离。对边长 3 至 6 核对强场展开到首个绕行项。
- [任意维晶格与分形地毯](output/pdf/carpets-zh.pdf)　用 `python -B scripts/check_carpets.py --full` 重算三维压强与两点函数、图案频率、初段误差和通道阻断，并用整数核对低温证书和前六代周期图的符号。省略 `--full` 时只重算到第四代，第五、六代读取存档。有限检验的范围与所需的无限体积论证分见附录和正文。

在仓库根目录执行上方命令。全套复算需安装 NumPy、mpmath 和 SymPy。`verify.py` 默认使用已存的整数系数表，重放有限恒等式与链正性、排除区间的计算证书。加 `--strips both` 会先用两组不同宽度的斜条带分别重建到 36 阶和 46 阶。两次重建均与存档一致。区间证明还依赖论文中对无限余项的估计。

`build.py` 生成全部中英文 PDF 并核对编号与参考文献。上表按论文列出核对结果。有限枚举无法验证热力学极限、微分代数独立性或变分最优误差，这些结论需要直接审阅证明。
