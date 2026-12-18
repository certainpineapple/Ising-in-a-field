# Conditional claims and corrections / 条件命题与修订

Use the [concordance](RECORDS.md) for editorial coverage. The table below
lists specific dependencies whose resolution would change the scope of the
published results. A pending source number identifies work to be checked.
The mathematical inputs themselves are stated in the manuscript.

| Source | What can be used now | What still needs a proof or a check |
| --- | --- | --- |
| 020, 021 | [Two-layer limit and overlap](paper/sections/plasma.tex), [strict amplitude inequality in terms of the neutral pressure](paper/sections/block_projection.tex) and [rational pressure example](paper/appendices/sign_codes.tex) | The mass and fugacity formulas must be justified for this neutral square, activity and pressure normalization to turn the numerical estimates near 1.06153 and 1.06051 into bounds. The [unconditional interval](paper/sections/amplitude_bounds.tex) is unchanged. |
| 244 | [Explicit estimates with logarithmic factors](paper/sections/thermal.tex), including mixed derivatives and a uniform bound for dilution | Removing logarithms requires uniform conditional bond means, summable short-range differences of bond covariances and the lower logarithmic term in the zero-field torus specific heat. The final subsection proves the implication from these three estimates. Their derivations in 049, 051 and 052 remain under review. |
| 245 | [Uniform table error, one critical column and the orders of the two worst truncation errors](paper/sections/critical_table.tex) | The full transition profile and the constants in the two maxima require the locally uniform real two-parameter magnetization limit. The last subsection states the hypothesis and proves its consequences. The relevant part of 056 remains under review. |

The [component estimates](paper/sections/components.tex) use the explicit magnetic
envelope and the real critical asymptotic. They are independent of the conditional
claims in this table. The estimates bound omission of large first components, assuming
exact evaluation of the remaining ratios.

## Corrections and scope

- In 291 the ceiling in the size bound matters at N = 19, where the
  integer is 39 and exceeds 22 + 4 log₂ N. The
  [corrected estimate](paper/sections/zero_one.tex) uses 23 + 4 log₂ N.
  The derivative order, temperature and requested input precision are
  unchanged. The program tests the counterexample explicitly.

- The vertex count in 281 omitted diagonal terms of positive field order
  with no vertical bonds. The [revised count](paper/sections/resonance_gap.tex)
  permits one such vertex at the next pole order. That case would have
  to connect two consecutive blocks in an inadmissible odd number of
  swaps. The coefficient and its threshold are unchanged.

- In 262 reflecting the area bound after factoring out the prescribed
  vertical zero requires the reduced degree. The corrected index is
  `d-v-j`. The [polygon argument](paper/sections/numerator_freedom.tex)
  proves this bound already follows from the other constraints, so no
  dimension in the table changes. The final column bounds the dimension
  from above. No lifting of arbitrary slices is claimed.
- In 201 the check of a leading modular residue excluded valid cancellation.
  The [counterexample and corrected calculation](paper/appendices/runs.tex)
  use q = 1/10 modulo 29. Replaying all 24 ratios at q = 1/2 left them unchanged.
- The [double-cover comparison](paper/sections/covers.tex) in 239 treats the
  ratio for towers of double covers. In the rooted comparison the proof stops
  at the total length of two disjoint negative cycles. The general claims are open
  in this manuscript. No larger range is needed for the torus estimates.
- The [five-vertex example](paper/sections/growth.tex) in 241 rules out
  coefficientwise use of the triangle inequality for pair disagreements.
  The local recurrence and the integral equation avoid this assumption.

## 中文说明

[记录对照表](RECORDS.md)给出逐份整理状态。以下列出影响正文结论范围的具体依赖。稿件中另有完整的数学条件，编号只用于跟踪审查。

| 编号 | 已可使用的部分 | 尚需核对的输入及影响 |
| --- | --- | --- |
| 020、021 | [双层极限与重叠](paper/sections/plasma.tex)、[用中性气体压强表示的严格振幅不等式](paper/sections/block_projection.tex)及[有理压强示例](paper/appendices/sign_codes.tex) | 质量与活度公式对本文中性方盒、活度和压强归一化的适用性待证。约 1.06153 和 1.06051 的估值依赖此条件。[无条件区间](paper/sections/amplitude_bounds.tex)保持不变。 |
| 244 | [含对数因子的显式估计](paper/sections/thermal.tex)，含混合导数及独立稀释的一致界 | 去掉对数需一致的条件键能均值界、近距离键能协方差差值的可求和估计和零场环面比热的对数下界。末节只证明从这三项条件到所述加强的推论。049、051、052 中的输入推导待核对。 |
| 245 | [表格一致误差、单个临界列和两种最坏截断误差的量级](paper/sections/critical_table.tex) | 完整过渡函数和两个极值常数需实轴磁化的双参数局部一致极限。末节列明假设并证明相应推论。056 中的相关部分待核对。 |

[连通分量估计](paper/sections/components.tex)只使用显式磁化包络及实轴临界渐近，不依赖表中所列条件性结论。该估计只控制舍去首次大分量的误差，保留项中的删点比仍按精确值计算。

291 在估计大小时遗漏了向上取整的影响。N = 19 时实际值 39 超过 22 + 4 log₂ N。[修订证明](paper/sections/zero_one.tex)改用 23 + 4 log₂ N，导数阶数、温度和所需精度均不变。程序单独检查了反例。

281 的顶点计数遗漏了场次数为正而不含竖键的对角项。[修订后的计数](paper/sections/resonance_gap.tex)允许下一阶出现一个这样的顶点。这时需要以不允许的奇数次交换连接两个连续块，故不贡献。系数公式和阈值均保留。

262 在除去指定竖向零点后，反射面积界应使用缩小后的次数，下标改为 `d-v-j`。[多边形论证](paper/sections/numerator_freedom.tex)证明其他条件已蕴含修订后的界，维数表不变。末列只给上界，未证明任意切片都能同时提升。

201 中的旧检验误拒了模素数下的首项抵消。[修订及反例](paper/appendices/runs.tex)采用 q = 1/10、模 29 的情形。q = 1/2 的 24 个比值重新计算后均未改变。

239 的[覆盖比值比较](paper/sections/covers.tex)适用于二重覆盖的复合。单点比较的阶数严格小于两个不交负圈的最小总长度。一般范围仍待证明，环面估计不需要扩大此范围。

241 的[五点反例](paper/sections/growth.tex)排除了将异号概率三角不等式逐系数使用的做法。局部递推和积分方程均不依赖此假设。
