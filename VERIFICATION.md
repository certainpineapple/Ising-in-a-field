# Reproduction and checks · 复算与核验

The release contains 34 pairs of papers, two collected editions and two short guides. The checks cover selected finite calculations, references and document assembly. A successful check cannot certify a mathematical proof, originality or completeness of the literature search.

本版含 34 篇论文的中英文稿、两本合订本及两份导读。程序检查部分有限计算、引文对应和文档装配。证明的正确性、结果的原创性和文献覆盖程度仍需读者独立判断。

E23 also has a [Lean 4 proof and axiom audit](lean/). The [correspondence table](lean/COVERAGE.md) links the manuscript statements to the formal declarations.

E23 另附 [Lean 4 证明和公理审计](lean/)。[对应表](lean/COVERAGE.md)可从原稿中的各个命题和公式跳转到相应的形式化声明。

## Inspect a checkout · 核查已发布的文件

Run from the repository root using Python 3.12 in a virtual environment. Install dependencies once. The verification and calculation commands then run offline. Keep Python assertions enabled.

在仓库根目录运行，建议用 Python 3.12 虚拟环境。安装依赖后，核查和复算可离线执行。请保留 Python 的断言检查。

```sh
python -m pip install -r requirements.txt
python -B -X utf8 tools/references.py --check
python -B -X utf8 tools/verify.py
python -B -X utf8 tools/run_checks.py
```

- [references.py](tools/references.py) checks citation keys against bibliography entries and their locations in [references.tsv](catalogue/references.tsv). Running it without `--check` rewrites the index. Links are extracted from the TeX files. The tool does not query external sites.
- [verify.py](tools/verify.py) compares each article with the text in its volume and checks guide targets, article links, the credit line and the blank PDF author fields.
- [run_checks.py](tools/run_checks.py) runs 45 scripts on copies in `tmp/`. It regenerates five JSON files and compares the parsed values against the checked-in data. Individual outputs and exit codes go to `logs/checks.json`.

引文脚本按篇核对引文键、书目和源码位置。省略 `--check` 会重新生成索引。工具只核对链接在文档中的对应关系，外部网页的可用性需另查。文档核查脚本逐页比对合订本与单篇正文，检查导读目标、文献链接、贡献句和作者字段。复算脚本在 `tmp/` 的副本中运行 45 个程序，重新生成五份 JSON，并逐项比较解析后的数据。各程序输出和退出码记录在 `logs/checks.json`。

## Scope of the calculations · 计算范围

| Papers | Selected checks | 复算内容 |
| --- | --- | --- |
| [A01](checks/interval/) | Coefficient rows, displayed bounds and finite graph identities | 系数行、表中界值及有限图恒等式 |
| [A02](checks/algebra/) · [A03](checks/covers/) · [A04](checks/rings/) | Box counts, Fourier reconstruction, spectral moments, derivative counts, cover interpolation and rooted increments | 长方体计数、Fourier 重建、谱矩、导数计数、覆盖插值和逐点增量 |
| [A25](checks/integrals/) | Small integer terms, finite boxes, field coefficients, two test integrals, finite-set criteria and frame geometry. The full Ising integral is beyond these tests. | 整数项、小盒、强场系数、两种测试积分、有限集判据和外框几何。未计算完整的 Ising 积分。 |
| [A06](checks/recurrence/) · [B08](checks/critical/) · [B09](checks/jump/) | Product cuts, carpet geometry and embeddings | 乘积图割边、地毯几何和嵌入 |
| [C12](checks/agler/) · [C13](checks/trees/) · [C14](checks/slopes/) | Finite responses, chain cumulants and directional coefficients | 有限图响应、链累积量和方向系数 |
| [C15](checks/layer-edge/) · [C16](checks/shear/) · [D18](checks/droplet/) | Transfer derivatives, short periods and moment identities | 转移矩阵导数、短周期及矩恒等式 |
| [E20](checks/grid/) · [E21](checks/layer-spectrum/) · [E23](checks/critical-matrix/) | Window ranks, layer correlations, fermionic signs and finite Schmidt spectra | 窗口秩、层关联、费米重排符号及有限系统的 Schmidt 谱 |
| [B26](checks/radial-order/) · [B27](checks/rim-width/) | Frame cells, oscillating tails, rectangle duality and channel recursion | 外框格点、振荡尾、矩形对偶和通道递推 |
| [B28](checks/pressure-states/) · [B34](checks/contour-response/) | Cut geometry, corner response and the junction after a modified frame | 割的几何、角点响应及修改外框后的接缝 |
| [B29](checks/ball-moments/) | Hyperbolic layers, shell moments and finite Gram matrices | 双曲层计数、壳层矩和有限 Gram 矩阵 |
| [A30](checks/recovery/) | Cumulative field expansion through order ten with exact arithmetic | 精确算术核对到第十阶的累计外场展开 |
| [D31](checks/pinning/) | Finite spin sums and cavity identities on a 3 by 3 torus | 3 × 3 环面的自旋求和和空腔恒等式 |
| [E21 four layers](checks/layer-spectrum/four_layers.py) | All 16 entries from the original Wick expansion and moment minors, the degree-five coefficient 6 and rational bounds on the determinant at π | 原收缩展开与矩行列式的 16 个矩阵元、五次项系数 6 和 π 处行列式的有理数区间 |
| [E22](checks/power-rank/) | Target kernels on integer windows and the logarithmic range | 整数窗口内的目标核和对数长度 |
| [E32](checks/bulk-spectrum/) | Conformal kernels, signed model spectra and trial spaces near the outer side | 共形核、模型谱的符号与外侧边界试探空间 |
| [E33](checks/strip-rank/) | Modular minors at widths 2–9 and the integer separation test at widths 2–18 | 宽 2 至 9 的模素数子式和宽 2 至 18 的整数分离检验 |
| [fixed](checks/fixed/) · [hankel](checks/hankel/) | Supplementary tests on digit patterns and earlier Hankel tables | 数字规则图案与早期 Hankel 数据的补充核查 |

Run the [four-layer check](checks/layer-spectrum/four_layers.py) alone with `python -B -X utf8 checks/layer-spectrum/four_layers.py`. It uses the original layer polynomials to check the signs and normalization independently of the monomial basis reduction. For the scaled matrix in E21 it certifies 563/10⁶ < det R(π) < 564/10⁶ by rational interval arithmetic. The proof in the paper uses the leading coefficient and transcendence of π.

[四层复算](checks/layer-spectrum/four_layers.py)可单独运行。程序从原始层多项式出发，独立于单项式换基核对收缩的符号与归一化。对于 E21 约去行因子后的矩阵，有理区间运算给出 563/10⁶ < det R(π) < 564/10⁶。正文证明只用行列式的最高次项和 π 的超越性。

Some programs check exact identities. Others report floating-point comparisons on small systems. The supplementary programs concern earlier calculations and do not add papers to this edition. Their presence implies no change in the [status of the earlier manuscripts](ARCHIVE.md).

部分程序核对精确恒等式，另一些报告小体系的浮点比较。最后一行是对早期计算的补充核查，[旧稿去向](ARCHIVE.md)仍按原表说明。

The [A25 program](checks/integrals/integrals.py) checks 1,856 rounded divisions and 240 dyadic grid points for two finite-set tests on the single site and the 3 by 3 square. Both integration checks use the geometric sequence 2^(-j) on 16 cells. The first uses a moderate smoothing scale and the second a wider contour. Neither evaluates the full Ising kernel or determines a critical constant.

[A25 程序](checks/integrals/integrals.py)核对了 1,856 组整除舍入，并在单格点和 3 × 3 方盒上对两种有限集判据检验了共 240 个二进网格点。两种积分都以几何数列 2^(-j) 的前 16 项作测试，分别使用适中的平滑尺度与较宽的围道。程序没有对完整 Ising 核求积，也没有计算临界常数。

The collected editions are self-contained. Each starts with a cover and four contents pages. The two stand-alone guides have the same page numbers but link to individual papers on the main branch. In a checkout containing local revisions, use the volumes or the local PDF links in [README](README.md).

中英文合订本都可离线阅读，卷首有封面和四页目录。独立导读沿用合订本的页码，点击题名会打开主分支的单篇。在本地修订版中请使用合订本或 [README](README.md) 的本地链接。

## Rebuild all PDFs · 重新编译

Use a TeX installation with XeLaTeX, fontspec, TikZ, TeX Gyre Termes and TeX Gyre Heros. Chinese text uses Noto Serif CJK SC and Noto Sans CJK SC, with SimSun, SimHei and Microsoft YaHei as Windows fallbacks. Run the calculation command above before the final log check.

请安装含 XeLaTeX、fontspec、TikZ、TeX Gyre Termes 和 TeX Gyre Heros 的 TeX 发行版。中文使用 Noto Serif CJK SC 和 Noto Sans CJK SC，Windows 下可回退到宋体、黑体和微软雅黑。最后一步会读取前述复算日志。

```sh
python -B -X utf8 tools/build.py
python -B -X utf8 tools/volume.py
python -B -X utf8 tools/verify.py --build-logs
```

Each article has a shared `main.tex` with `en.tex` and `zh.tex` entry points. For a single pair, use e.g. `python -B -X utf8 tools/build.py algebra`. Rebind both volumes after changing any paper. The last command compares file digests within the current build, citation lists, section numbering and LaTeX labels across languages. Timestamps and fonts can change PDF bytes and pagination between machines.

每篇中英文共用 `main.tex`，编译入口为 `en.tex` 与 `zh.tex`。例如只编译 A02 可用 `python -B -X utf8 tools/build.py algebra`。修改单篇后需重新装订。最后一步核对本次编译的文件摘要及中英文稿的引文、章节编号和 LaTeX 标签。不同机器的时间戳和字体可能改变 PDF 字节和分页。
