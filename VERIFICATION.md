# Verification and reproduction

Run commands from the repository root using Python 3.10 or newer. The matrix checks use NumPy. Python 3.12.10 and NumPy 1.26.4 were used for the runs below. Leave Python assertions enabled.

```sh
python -m pip install numpy
python -B scripts/verify.py
python -B scripts/verify.py --strips both
```

The first verification command replays the finite checks using the stored pressure polynomials. The second also reconstructs the input at degrees 36 and 46 with distinct strip widths. Use `--strips 36` or `--strips 46` for a single reconstruction. The degree-46 computation is the most expensive step. Generated comparison files go into a temporary directory.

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

Use XeLaTeX and BibTeX with the packages listed in [the preamble](paper/preamble.tex). The fonts are TeX Gyre Termes and Heros and Noto Serif and Sans CJK SC, with Windows font fallbacks. Run the full build or select one of `matrices`, `edge`, `chains`, `mixed`.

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

## 中文复算说明

在仓库根目录执行上方命令。`verify.py` 默认使用已存的整数系数表，重放有限恒等式与链正性、排除区间的计算证书。加 `--strips both` 会先用两组不同宽度的斜条带分别重建到 36 阶和 46 阶。两次重建均与存档一致。区间证明还依赖论文中对无限余项的估计。

`build.py` 生成全部中英文 PDF 并核对编号与参考文献。上表按论文列出核对结果。有限枚举无法验证热力学极限、微分代数独立性或变分最优误差，这些结论需要直接审阅证明。
