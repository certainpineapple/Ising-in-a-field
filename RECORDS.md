# Source concordance / 研究记录对照表

The 299 IDs identify research records of different kinds. A row can include several results, a computation, an unsuccessful approach, or a revision. Only the linked arguments are claimed in this edition. The status describes editorial coverage, with verification documented separately in [VERIFICATION.md](VERIFICATION.md).

这张表保留各份记录的原题。标题只描述原稿讨论的问题，不能据此推断结论成立。正文中的命题、假设、证明及其修订决定具体范围。待整理的材料不作为证明前提。

| Treatment / 处理状态 | Records / 份数 |
| --- | ---: |
| Derivation in manuscript / 已收入推导 | 143 |
| Subsumed by another argument / 已合并 | 1 |
| Part of the argument / 部分收入 | 2 |
| Superseded with explanation / 已修订 | 4 |
| Pending treatment / 待整理 | 149 |

The [inventory](paper/inventory.json) records source file fingerprints and cross-links. A link in that inventory can be a forward reference or a comparison. Mathematical dependencies are given in the text.

## 001–015　Tensor geometry and local observables · 张量几何与局部观测量

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 001 | 二维有场 Ising 模型的带权码张量与条带压强界 | Derivation in manuscript / 已收入推导 | [thm:strip-gap](paper/sections/strip_gap.tex#L25) [eq:strip-sharp](paper/sections/strip_gap.tex#L35) [prop:weighted-code](paper/sections/strip_gap.tex#L145) [eq:entropy-gap](paper/sections/strip_gap.tex#L198) [eq:strip-derivative](paper/sections/strip_gap.tex#L232) [sec:strip-verify](paper/sections/strip_gap.tex#L253) Weighted code min-entropy, nested strip bounds, the first nonzero term and signed interpolation errors. / 带权码最小熵、条带嵌套界、首个非零项及带符号的插值误差。 |
| 002 | 有场正方晶格 Ising 压强的混合导数能否满足代数关系 | Derivation in manuscript / 已收入推导 | [thm:mixed](paper/sections/mixed_derivatives.tex#L13) [lem:mixed-linear](paper/sections/mixed_derivatives.tex#L25) [eq:mixed-stable](paper/sections/mixed_derivatives.tex#L79) [eq:mixed-truncate](paper/sections/mixed_derivatives.tex#L92) Algebraic independence of isotropic mixed pressure derivatives from the growing area band and logarithmic monodromy. / 用增长的面积带与对数绕行证明各向同性压强混合导数的代数独立性。 |
| 003 | 带评分的外幂能否给出二维有场 Ising 压强 | Derivation in manuscript / 已收入推导 | [thm:exterior](paper/sections/scored_exterior.tex#L36) [lem:exterior-scale](paper/sections/scored_exterior.tex#L53) [thm:exterior-ising](paper/sections/scored_exterior.tex#L198) [cor:exterior-energy](paper/sections/scored_exterior.tex#L293) [prop:exterior-dual](paper/sections/scored_exterior.tex#L323) [app:dyadic](paper/appendices/dyadic.tex#L1) A dyadic identity for homogeneous scores on a fixed geometry, controlled signed limits, two Ising counterexamples and an integrated derivative bound. / 固定几何的齐次评分及受控有符号极限的倍温恒等式、两种 Ising 反例与导数积分误差界。 |
| 004 | 消去一半自旋后，外幂能否处理相邻格点共享的约束 | Derivation in manuscript / 已收入推导 | [sec:decimation](paper/sections/decimation.tex#L1) [lem:basis-curvature](paper/sections/decimation.tex#L28) [thm:decimation](paper/sections/decimation.tex#L107) [eq:disk-pressure](paper/sections/decimation.tex#L183) Separated local scores, a three-point weak-field obstruction and lower bounds on absolute rank density. / 分离局部评分的曲率界、弱场三点障碍和绝对秩密度下界。 |
| 005 | 把有场配分函数放入外幂的一个导数 | Derivation in manuscript / 已收入推导 | [prop:global-probe](paper/sections/pressure_probe.tex#L21) [thm:probe-block](paper/sections/pressure_probe.tex#L83) [prop:probe-difference](paper/sections/pressure_probe.tex#L141) [cor:probe-copies](paper/sections/pressure_probe.tex#L219) Partition function from one column score, optimal product rejection, finite differences and copy bounds for specified readings. / 单列评分读取配分函数、最优乘积拒绝采样、有限差分与指定读数的拷贝数界。 |
| 006 | 从单份二元码张量的谱值之差提取有场 Ising 的局部概率 | Derivation in manuscript / 已收入推导 | [lem:copy-column](paper/sections/local_codes.tex#L24) [prop:code-formula](paper/sections/local_codes.tex#L61) [thm:code-reading](paper/sections/local_codes.tex#L143) [thm:code-boundary](paper/sections/local_codes.tex#L240) [prop:code-quotient](paper/sections/local_codes.tex#L344) [thm:code-seam](paper/sections/local_codes.tex#L365) [app:local-code](paper/appendices/local_codes.tex#L1) Binary column duplication, local probabilities with a bounded denominator, nested field bounds, quotient counterexamples and a seam selection bound. / 二元列复制、分母有下界的局部概率、外场嵌套区间、取商反例与接缝选样下界。 |
| 007 | 有场 Ising 的四点 Pfaffian 偏差与磁化方程 | Pending treatment / 待整理 |   |
| 008 | 正外场下最近邻协方差与压强的微分限制 | Pending treatment / 待整理 |   |
| 009 | 从 Bethe 值、偶度子图和两个局部分支得到压强下界 | Pending treatment / 待整理 |   |
| 010 | 正外场增大时，横向关联怎样约束逆关联长度 | Pending treatment / 待整理 |   |
| 011 | 用投影宽度控制磁化的有限区域误差 | Pending treatment / 待整理 |   |
| 012 | 通过零场多点函数重建磁化与压强增量 | Pending treatment / 待整理 |   |
| 013 | 临界磁化振幅的上下界 | Pending treatment / 待整理 |   |
| 014 | 从同一个全平面零场核提取所有局部加场系数 | Pending treatment / 待整理 |   |
| 015 | 配套子式的共享符号投影 | Pending treatment / 待整理 |   |

## 016–030　Directional decay and shared projections · 方向衰减与共享投影

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 016 | 一般实外场下圆柱压强和磁化误差的衰减率 | Pending treatment / 待整理 |   |
| 017 | 把均匀外场集中到随机格点的代价 | Pending treatment / 待整理 |   |
| 018 | 临界弱场中独立保留位置的最优夹角 | Pending treatment / 待整理 |   |
| 019 | 共享外场符号后的压强转折与方差界 | Pending treatment / 待整理 |   |
| 020 | 双层临界压强与中性库仑气体给出的磁化振幅界 | Pending treatment / 待整理 |   |
| 021 | 成对插入的局部约束使压强的夹角界严格收紧 | Pending treatment / 待整理 |   |
| 022 | 用四层实旋转实现外场配分函数，逐条消去共享符号 | Pending treatment / 待整理 |   |
| 023 | 均匀非零场压强的旋转积分与逐尺度修正 | Pending treatment / 待整理 |   |
| 024 | 一般外场的独立链展开、局部最优性与首次绕行项 | Pending treatment / 待整理 |   |
| 025 | 一般非零外场的二维旋转积分级数 | Pending treatment / 待整理 |   |
| 026 | 错位长方形的跨块展开与三块共享投影 | Pending treatment / 待整理 |   |
| 027 | 自适应切线、激活计数与三色张量的谱约束 | Pending treatment / 待整理 |   |
| 028 | 三键路径的最优旋转与共享二元标签 | Pending treatment / 待整理 |   |
| 029 | 整条链的共享标签与有场压强 | Pending treatment / 待整理 |   |
| 030 | 任意方向的逆关联长度和有限圆柱误差 | Pending treatment / 待整理 |   |

## 031–047　Interpolation and winding terms · 插值与绕行项

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 031 | 用同一组低温多项式同时展开冷端和热端 | Derivation in manuscript / 已收入推导 | [prop:recover-hot](paper/sections/temperature_curve.tex#L25) [lem:temperature-squares](paper/sections/temperature_curve.tex#L126) [thm:curve-positive](paper/sections/temperature_curve.tex#L193) [thm:temp-taylor](paper/sections/temperature_curve.tex#L335) [app:temperatures](paper/appendices/temperatures.tex#L1) [app:temperature-round](paper/appendices/temperatures.tex#L95) [app:temperature-examples](paper/appendices/temperatures.tex#L176) Conversion of three expansions, disk curve, Taylor tails and rational examples. / 三种展开的转换、圆盘曲线、Taylor 余项与有理算例。 |
| 032 | 两个正实部函数、零场端点与有场压强区间 | Derivation in manuscript / 已收入推导 | [thm:curve-positive](paper/sections/temperature_curve.tex#L193) [thm:thermal-schur](paper/sections/thermal_schur.tex#L7) [prop:temp-atoms](paper/sections/thermal_schur.tex#L31) [lem:temp-schur](paper/sections/thermal_schur.tex#L71) [prop:temp-weak](paper/sections/thermal_schur.tex#L182) [app:temperature-round](paper/appendices/temperatures.tex#L95) [app:temperature-examples](paper/appendices/temperatures.tex#L176) Positive real parts, endpoint atoms, Schur ranges and weak-field comparisons. / 正实部、端点原子、Schur 范围与弱场比较。 |
| 033 | 用零场和纯虚场的精确值限制真实外场压强 | Derivation in manuscript / 已收入推导 | [thm:four-anchors](paper/sections/four_anchors.tex#L23) [eq:four-pair](paper/sections/four_anchors.tex#L73) [eq:four-lower](paper/sections/four_anchors.tex#L28) [eq:four-width](paper/sections/four_anchors.tex#L34) [eq:four-series](paper/sections/four_anchors.tex#L139) [cor:four-fixed](paper/sections/four_anchors.tex#L220) [sec:four-check](paper/sections/four_anchors.tex#L261) Four exact masses on the spectral curve, pressure interpolation, fixed-temperature case and denominator restriction. / 谱曲线上的四个精确质量、压强插值、固定温度情形与分母限制。 |
| 034 | 用同一 Lee–Yang 测度把多个外场的压强和磁化界传到弱场 | Derivation in manuscript / 已收入推导 | [prop:measure-kernels](paper/sections/shared_measure.tex#L25) [prop:measure-dual](paper/sections/shared_measure.tex#L71) [thm:measure-example](paper/sections/shared_measure.tex#L111) [prop:measure-finite](paper/sections/shared_measure.tex#L184) [app:measure-table](paper/appendices/field_data.tex#L1) [app:measure-check](paper/appendices/field_data.tex#L92) Joint pressure and magnetization enclosures, auxiliary tables, continuous kernel certification and finite-sign relaxation. / 压强与磁化联合界、辅助表、连续核的核验和有限符号放宽。 |
| 035 | 从固定外场的收敛到全温度、全外场的一致收敛 | Derivation in manuscript / 已收入推导 | [eq:pin-fredholm](paper/sections/clustering.tex#L95) [eq:pin-diagonal](paper/sections/clustering.tex#L130) [eq:pin-sum](paper/sections/clustering.tex#L57) [cor:pin-envelope](paper/sections/clustering.tex#L189) [thm:uniform-field](paper/sections/uniform_field.tex#L17) [eq:uniform-M](paper/sections/uniform_field.tex#L26) [eq:uniform-p](paper/sections/uniform_field.tex#L31) [eq:uniform-simple](paper/sections/uniform_field.tex#L91) Ordered covariance estimate, bounds uniform in coupling and field, finite quadrature error and pointwise comparison. / 有序相协方差估计、耦合和场的一致误差界、有限求积误差与逐点比较。 |
| 036 | 双端谱曲线提供了哪些固定温度数据没有的约束 | Derivation in manuscript / 已收入推导 | [def:moment-class](paper/sections/moment_witness.tex#L10) [lem:moment-true](paper/sections/moment_witness.tex#L31) [thm:moment-separation](paper/sections/moment_witness.tex#L59) [lem:moment-correction](paper/sections/moment_witness.tex#L87) [lem:moment-concave](paper/sections/moment_witness.tex#L143) [app:measure-check](paper/appendices/field_data.tex#L92) Four positive measures satisfying the exact moments, both log constraints and global concavity. The width comparison applies to this information class. / 四份正测度满足精确矩、两个对数约束及全域凹性。宽度比较限于指定的信息类。 |
| 037 | 有明确低温范围的 Lee–Yang 角密度界 | Derivation in manuscript / 已收入推导 | [thm:ordered-density](paper/sections/ordered_moments.tex#L17) [eq:ordered-density](paper/sections/ordered_moments.tex#L28) [lem:perimeter](paper/sections/contours.tex#L90) [lem:area-count](paper/sections/contours.tex#L201) [eq:contour-sums](paper/appendices/contours.tex#L15) Disk and angular density bounds through q = 2/7, using the nested contour and walk estimates. / 利用嵌套轮廓与游走估计给出含 q = 2/7 端点的圆盘及角密度界。 |
| 038 | 低温下固定温度矩的精确误差阶与双端法的指数改进 | Derivation in manuscript / 已收入推导 | [thm:ordered-widths](paper/sections/ordered_moments.tex#L136) [eq:ordered-change](paper/sections/ordered_moments.tex#L210) [eq:ordered-lower](paper/sections/ordered_moments.tex#L270) [eq:ordered-test](paper/sections/ordered_moments.tex#L300) [sec:ordered-check](paper/sections/ordered_moments.tex#L285) All-order lower and upper bounds for the fixed-temperature information class and comparison using the full cold polynomials. / 固定温度信息类的任意阶上下界及与完整低温多项式的比较。 |
| 039 | 只改变一个方向的耦合，用两个正交圆柱求有场压强与磁化 | Pending treatment / 待整理 |   |
| 040 | 双端圆柱系数的近似计算与热端传播模式展开 | Pending treatment / 待整理 |   |
| 041 | 一条自旋链的零点如何强制双端谱几何 | Pending treatment / 待整理 |   |
| 042 | 斜圆柱在冷热两端的首次差异 | Pending treatment / 待整理 |   |
| 043 |  | Pending treatment / 待整理 |   |
| 044 |  | Pending treatment / 待整理 |   |
| 045 | 斜圆柱上所有含一次列的绕行图 | Pending treatment / 待整理 |   |
| 046 | 从窄条带恢复有场平面的低温多项式 | Pending treatment / 待整理 |   |
| 047 | 利用谱曲线上的 Lee–Yang 无零弧改进有场压强与磁化插值 | Pending treatment / 待整理 |   |

## 048–062　Critical scaling and complex zeros · 临界标度与复零点

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 048 | 任意实外场背景下二维 Ising 模型的近临界无零区 | Derivation in manuscript / 已收入推导 | [thm:field-blocks](paper/sections/field_blocks.tex#L24) [lem:block-compare](paper/sections/field_blocks.tex#L63) [lem:block-induct](paper/sections/field_blocks.tex#L98) [eq:block-reconstruct](paper/sections/field_blocks.tex#L135) [prop:block-test](paper/sections/field_blocks.tex#L174) [cor:block-response](paper/sections/field_blocks.tex#L294) [app:cone](paper/appendices/cone.tex#L1) Separate real-field comparison, phase reconstruction, the near-critical strip and response bounds in the plane and on specified tori. / 分列实场比较、相位重建、近临界无零带及平面和指定环面的响应界。 |
| 049 | 磁场尺度上的整块边界比较 | Pending treatment / 待整理 |   |
| 050 | 二维 Ising 模型在临界弱实场下的复温度无零区 | Pending treatment / 待整理 |   |
| 051 | 混合正负边界对键能的影响及复温度尺度的改进 | Pending treatment / 待整理 |   |
| 052 | 正方格 Ising 模型的磁场如何截断临界比热的对数发散 | Pending treatment / 待整理 |   |
| 053 | 临界等温线上的键能振幅和热容常数项 | Pending treatment / 待整理 |   |
| 054 | 临界温度下磁化的温度响应与混合导数 | Pending treatment / 待整理 |   |
| 055 | 高阶热响应的有场临界极限 | Pending treatment / 待整理 |   |
| 056 | 热场与磁场同时趋于临界时的正方格压强标度函数 | Pending treatment / 待整理 |   |
| 057 | 任意阶的近邻计数与二次项相减 | Pending treatment / 待整理 |   |
| 058 | 磁场尺度上的复温度无零圆盘与临界标度函数在原点的解析性 | Pending treatment / 待整理 |   |
| 059 | 有场 Fisher 零点的距离和计数 | Pending treatment / 待整理 |   |
| 060 | 用复磁场传播温度展开，控制临界窗口内的周期盒误差 | Pending treatment / 待整理 |   |
| 061 | 二维 Ising 的 Lee–Yang 间隙振幅极限 | Pending treatment / 待整理 |   |
| 062 | 高温侧 Lee–Yang 边缘的磁化发散与周期盒首零误差 | Pending treatment / 待整理 |   |

## 063–088　Transfer spectra and finite tori · 转移谱与有限环面

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 063 | 正外场二维 Ising 模型的传播能量与局部观测量的因子分解 | Pending treatment / 待整理 |   |
| 064 | 任意固定正场下的最低激发带、圆柱压强首项与正方环面相消 | Pending treatment / 待整理 |   |
| 065 | 从共同的绕行标签得到一般有场压强、磁化和有限环面余项 | Pending treatment / 待整理 |   |
| 066 | 两个单边界为何失败 | Pending treatment / 待整理 |   |
| 067 | 四副本中的两个共同标签与一条配分函数不等式 | Pending treatment / 待整理 |   |
| 068 | 非零外场下环面随机流分量的几何代价 | Pending treatment / 待整理 |   |
| 069 | 正方形绕行的下一项及压强、磁化的双向逼近 | Pending treatment / 待整理 |   |
| 070 | 非零场三点截断关联的指数率与四副本下界 | Pending treatment / 待整理 |   |
| 071 | 三张环面组合的精确误差指数 | Pending treatment / 待整理 |   |
| 072 | 用同一行宽的五张环面求一般实场压强与磁化 | Pending treatment / 待整理 |   |
| 073 | 五张环面组合在固定实场的精确误差指数 | Pending treatment / 待整理 |   |
| 074 | 从三张同宽环面控制无限平面的压强与磁化 | Pending treatment / 待整理 |   |
| 075 | 两个方向的逆关联长度怎样由有限量双侧确定 | Pending treatment / 待整理 |   |
| 076 | 两张同宽环面和一个标量递推 | Pending treatment / 待整理 |   |
| 077 | 强场下的两条独立绕行与三点截断关联 | Pending treatment / 待整理 |   |
| 078 | 有场压强误差、平面三点与贝塞尔过渡 | Pending treatment / 待整理 |   |
| 079 | 正外场下，两份无源随机流的连通率与自旋截断关联严格分离 | Pending treatment / 待整理 |   |
| 080 | 从两条独立绕行中分离可求导的正项 | Pending treatment / 待整理 |   |
| 081 | 一般固定外场下，三张与五张环面的磁化误差主项 | Pending treatment / 待整理 |   |
| 082 | 非零外场下转移谱的任意固定能窗与圆柱压强 | Pending treatment / 待整理 |   |
| 083 | 带权主子式怎样用短条带选择长边界构型 | Pending treatment / 待整理 |   |
| 084 | 从宽度受限的转移矩阵得到任意固定倍数的误差指数 | Pending treatment / 待整理 |   |
| 085 | 整数倍误差指数所需的构型数与五张环面的偏差检验 | Pending treatment / 待整理 |   |
| 086 | 有限环面上同时消去多种传播长度的误差 | Pending treatment / 待整理 |   |
| 087 | 两个初始迹与可计算的切比雪夫外推 | Pending treatment / 待整理 |   |
| 088 | 圆柱周长生成函数的解析延拓与平面压强、磁化级数 | Pending treatment / 待整理 |   |

## 089–112　Tilted periods and coefficient recovery · 斜周期与系数恢复

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 089 | 斜周期的整数绕行标签和逐动量的谱对数 | Pending treatment / 待整理 |   |
| 090 | 从斜周期压强恢复两倍质量以下的转移谱 | Pending treatment / 待整理 |   |
| 091 | 从有限个斜圆柱压强构造平面压强与磁化 | Pending treatment / 待整理 |   |
| 092 | 两份激发的权重与非线性压强修正的首次偏差 | Pending treatment / 待整理 |   |
| 093 | 强场下分离整条相邻自旋对能带 | Pending treatment / 待整理 |   |
| 094 | 第二条带的解析延拓与首个非零动量项 | Pending treatment / 待整理 |   |
| 095 | 不同倾斜周期的共同复矩与压强、磁化的有限区间 | Pending treatment / 待整理 |   |
| 096 | 斜向半步转移谱的边缘相位 | Pending treatment / 待整理 |   |
| 097 | 复矩方法在每个非零实场严格超过单区间的切比雪夫指数 | Pending treatment / 待整理 |   |
| 098 | 从共同复矩中扣除权重为一的主态 | Pending treatment / 待整理 |   |
| 099 | 六阶等边数据留下多大的不确定性 | Pending treatment / 待整理 |   |
| 100 | 每个有限宽度上的斜向谱不等式 | Pending treatment / 待整理 |   |
| 101 | 带相位的压强与磁化公式及显式误差 | Pending treatment / 待整理 |   |
| 102 | 交错动量下的两个半步根 | Pending treatment / 待整理 |   |
| 103 | 用有限个圆柱压强读出交错动量的色散值 | Pending treatment / 待整理 |   |
| 104 | 两个周期变量上的整片系数消去 | Pending treatment / 待整理 |   |
| 105 | 交错动量附近两条带的共同解析方程 | Pending treatment / 待整理 |   |
| 106 | 由圆柱压强差恢复任意方向的逆关联长度 | Pending treatment / 待整理 |   |
| 107 | 强场下所有方向的逆关联长度及其一次修正 | Pending treatment / 待整理 |   |
| 108 | 从一组宽度至多 m 的圆柱恢复平面压强至 floor(11m/3) − 1 阶 | Pending treatment / 待整理 |   |
| 109 | 双变量压强系数的整数算法与复算 | Pending treatment / 待整理 |   |
| 110 | 二维有场 Ising 磁多项式的三处首项差异和五行扩展 | Pending treatment / 待整理 |   |
| 111 | 五张环面的独立整数复算 | Pending treatment / 待整理 |   |
| 112 | 用有限循环群投影证明二维消失阶 | Pending treatment / 待整理 |   |

## 113–133　Open strips and inverse problems · 开放条带与反问题

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 113 | 斜向转移中两颗负自旋的相对距离与束缚阈值 | Pending treatment / 待整理 |   |
| 114 | 两方向圆柱行列式的首个允许系数有代数生成函数 | Pending treatment / 待整理 |   |
| 115 | 方窗恢复的第一处偏差与第 36 阶压强多项式 | Pending treatment / 待整理 |   |
| 116 | 强场下斜向圆柱压强和的第二个指数 | Pending treatment / 待整理 |   |
| 117 | 从五个相邻长度的读数消去两条压强修正 | Pending treatment / 待整理 |   |
| 118 | 任意非零场下固定总动量的离散衰减率与圆柱压强 | Pending treatment / 待整理 |   |
| 119 | 只用全正边界的菱形条带求压强与磁化 | Pending treatment / 待整理 |   |
| 120 | 四条全正边界斜条带的压强公式 | Derivation in manuscript / 已收入推导 | [thm:four-strips](paper/sections/strips.tex#L22) [lem:strip-cylinder](paper/sections/strips.tex#L44) [app:strips](paper/appendices/strips.tex#L1) Four finite diagonal strips recover the pressure through degree 2s+3. / 四条有限斜条带恢复压强至 2s+3 阶。 |
| 121 | 四条带公式的首次偏差与变号点 | Pending treatment / 待整理 |   |
| 122 | 固定强场时开条带压强的第二项及其非零振幅 | Pending treatment / 待整理 |   |
| 123 | 一般非零外场下从全正边界恢复最慢衰减 | Pending treatment / 待整理 |   |
| 124 | 全正条带序列的秩下界与有限线性递推的限制 | Pending treatment / 待整理 |   |
| 125 | 从单个边界负点的响应消去全部单点传播 | Pending treatment / 待整理 |   |
| 126 | 两个传播长度恢复任意层数的强场压强 | Pending treatment / 待整理 |   |
| 127 | 任意非零场的谱乘积界、各方向压强界与有限条带误差 | Pending treatment / 待整理 |   |
| 128 | 两个退化点具有不同重数时的最优解析曲线 | Pending treatment / 待整理 |   |
| 129 | 任意斜周期的两组冷、热端约束与实场磁化 | Pending treatment / 待整理 |   |
| 130 | 对所有实动量一致的斜向谱行列式 | Pending treatment / 待整理 |   |
| 131 | 方窗有限卷积矩阵的逆与指数衰减 | Pending treatment / 待整理 |   |
| 132 | 用方窗内的圆柱压强与三次线性求解计算平面压强 | Pending treatment / 待整理 |   |
| 133 | 热端次数的加倍及角点求值的显式指数 | Pending treatment / 待整理 |   |

## 134–165　Corner elimination and spectral thresholds · 角点消元与谱阈值

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 134 | 用有限试探向量包围平面压强及磁化 | Pending treatment / 待整理 |   |
| 135 | 方窗两侧的极点约束与更高阶的平面压强 | Pending treatment / 待整理 |   |
| 136 | 内移角点与方窗内全部消失条件 | Pending treatment / 待整理 |   |
| 137 | 角点两条边的独立条件数 | Pending treatment / 待整理 |   |
| 138 | 逐层消去方窗角外的数据 | Pending treatment / 待整理 |   |
| 139 | 温度多项式与角点最后两列 | Pending treatment / 待整理 |   |
| 140 | 用少量翻转自旋计算任意方向的前若干层 | Pending treatment / 待整理 |   |
| 141 | 第二层的三点计算与宽度十的第 38 阶压强 | Pending treatment / 待整理 |   |
| 142 | 任意固定层共用一个二次函数域 | Pending treatment / 待整理 |   |
| 143 | 任意方向的第二层公式 | Pending treatment / 待整理 |   |
| 144 | 第二个长度的两项组合与一般实场的求和 | Pending treatment / 待整理 |   |
| 145 | 整数线上的连通迹与两个长度二的周期 | Pending treatment / 待整理 |   |
| 146 | 用平稳行的矩消去远处整组标签的消失 | Pending treatment / 待整理 |   |
| 147 | 所有层的极点只需两对固定位置 | Pending treatment / 待整理 |   |
| 148 | 每层的全部长度和角度由有限个系数决定 | Pending treatment / 待整理 |   |
| 149 | 用四个端点的距离改进每层分子的次数 | Pending treatment / 待整理 |   |
| 150 | 第三层的十六次分子 | Pending treatment / 待整理 |   |
| 151 | 达到距离上限的路径与二元步串 | Pending treatment / 待整理 |   |
| 152 | 全部层的最高次项及其生成函数 | Pending treatment / 待整理 |   |
| 153 | 用两个自由端点消去单点根 | Pending treatment / 待整理 |   |
| 154 | 第四、第五层的完整温度多项式 | Pending treatment / 待整理 |   |
| 155 | 固定强外场下的移动分支点与圆柱压强和 | Pending treatment / 待整理 |   |
| 156 | 斜向压强和的阈值曲线至四阶 | Pending treatment / 待整理 |   |
| 157 | 五个圆柱平均值对平面压强的渐近夹逼 | Pending treatment / 待整理 |   |
| 158 | 不使用平面压强定位移动阈值 | Pending treatment / 待整理 |   |
| 159 | 强场下随长度增加行列式阶数，严格改进压强收敛指数 | Pending treatment / 待整理 |   |
| 160 | 由有限圆柱定位移动阈值的指数收敛公式 | Pending treatment / 待整理 |   |
| 161 | 斜向读数和任意固定阶行列式的场展开首项 | Pending treatment / 待整理 |   |
| 162 | 单条近对角圆柱压强差的第二尺度 | Pending treatment / 待整理 |   |
| 163 | 一般非零实场的有限压强与磁化双侧估计 | Pending treatment / 待整理 |   |
| 164 | 一般非零实场下正二次型区间的精确收敛指数 | Pending treatment / 待整理 |   |
| 165 | 固定小斜率偏移下的单圆柱阈值和过渡系数 | Pending treatment / 待整理 |   |

## 166–186　Variational matrices and corner spectra · 矩阵变分与角谱

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 166 | 有场正方晶格角转移矩阵的全部外幂首项 | Derivation in manuscript / 已收入推导 | [lem:cut](paper/sections/cuts.tex#L30) [thm:grades](paper/sections/cuts.tex#L129) [app:corners](paper/appendices/reproducibility.tex#L53) All exterior powers, ties and leading coefficients at fixed size. / 有限尺寸的全部外幂、同阶并列与首项。 |
| 167 | 固定非零实场下的角谱上界和中心磁化误差 | Derivation in manuscript / 已收入推导 | [lem:odd-count](paper/sections/cuts.tex#L90) [lem:root](paper/sections/cones.tex#L19) [thm:corner-upper](paper/sections/cones.tex#L76) [prop:central](paper/sections/cones.tex#L265) Analytic traces, determinant limit, ordered spectra and truncation errors for exact eigenpairs. / 解析迹、行列式极限、有序谱与精确本征对的截断误差。 |
| 168 | 每个非零场的角谱下界 | Derivation in manuscript / 已收入推导 | [thm:corner-lower](paper/sections/cones.tex#L129) [eq:two-sided](paper/sections/cones.tex#L138) [cor:schmidt](paper/sections/cones.tex#L210) Half-corner conjugation and required Schmidt rank at fixed nonzero field. / 半角共轭和固定非零场的 Schmidt 秩界。 |
| 169 | 整个行转移幂的张量列分解 | Derivation in manuscript / 已收入推导 | [thm:row-cuts](paper/sections/rows.tex#L29) [eq:two-ports](paper/sections/rows.tex#L33) [eq:log-tail](paper/sections/cones.tex#L226) Two-edge cut and relative Frobenius tails for whole powers. / 整个转移幂的双开口切割与相对 Frobenius 余项。 |
| 170 | 逐次平方的先验界与整数残差核验 | Derivation in manuscript / 已收入推导 | [prop:cylinder](paper/sections/rows.tex#L136) [lem:tt](paper/sections/rows.tex#L231) [thm:doubling](paper/sections/rows.tex#L262) [eq:residual](paper/appendices/transfer.tex#L17) [app:transfer](paper/appendices/transfer.tex#L1) Cylinder corrections, constructive rank bound, residual arithmetic and two enclosures. / 圆柱误差、可构造的秩界、残差算术及两组区间。 |
| 171 | 单条边界向量的全部切割与主本征值核验 | Derivation in manuscript / 已收入推导 | [eq:one-port](paper/sections/rows.tex#L35) [eq:gap-row](paper/sections/rows.tex#L147) [eq:strip-tail](paper/sections/rows.tex#L143) [prop:temple](paper/sections/rows.tex#L321) [app:transfer](paper/appendices/transfer.tex#L1) Perron vector tails, spectral exclusion, Schwarz bound and four enclosures. / 主向量尾界、次本征值排除、Schwarz 界及四组区间。 |
| 172 | 用一个固定线性映射的完全有界范数表示压强 | Derivation in manuscript / 已收入推导 | [thm:cb](paper/sections/local.tex#L45) [eq:balance](paper/sections/local.tex#L111) [cor:oh](paper/sections/local.tex#L167) [prop:local-net](paper/sections/local.tex#L186) [prop:deriv-local](paper/sections/local.tex#L225) [app:trials](paper/appendices/transfer.tex#L114) Alternating trial, balanced row bound, operator Hilbert space, convergence and interpolation. / 交替伴随、配平行界、算子 Hilbert 空间、收敛及插值。 |
| 173 | 从同一外场的两个矩阵直接求磁化 | Derivation in manuscript / 已收入推导 | [thm:quad](paper/sections/response.tex#L27) [cor:m-limit](paper/sections/response.tex#L97) [app:trials](paper/appendices/transfer.tex#L114) Concavity, single-field spin enclosures and the additional strip witness. / 凹性、单场磁化区间和独立条带证书。 |
| 174 | 完全有界范数的每一级放大都严格增长 | Derivation in manuscript / 已收入推导 | [lem:irreducible](paper/sections/strict.tex#L7) [thm:strict](paper/sections/strict.tex#L39) Strict improvement for every dimension via irreducible blocks and an extra row or column. / 逐维严格提高，包含不可约分块和增添行列。 |
| 175 | 逐行扩张矩阵在两侧交替作用下的秩尾下界 | Derivation in manuscript / 已收入推导 | [thm:spread](paper/sections/gap.tex#L23) [eq:spread](paper/sections/gap.tex#L28) [eq:peel](paper/sections/gap.tex#L72) [eq:Wstack](paper/sections/gap.tex#L97) [eq:stack-factor](paper/sections/gap.tex#L107) Relative rank tail for a stack over any nonzero positive semidefinite bottom. / 任意非零半正定底边上多行叠加的相对秩尾下界。 |
| 176 | 两矩阵变分法逼近一般有场压强的最优误差量级 | Derivation in manuscript / 已收入推导 | [thm:optimal-gap](paper/sections/gap.tex#L161) [eq:optimal-gap](paper/sections/gap.tex#L164) [eq:mixed-ratio](paper/sections/gap.tex#L207) [eq:gap-rate](paper/sections/gap.tex#L171) Mixed contraction and two-sided pressure error in this hierarchy. / 混合收缩和本变分层级压强误差的上下界。 |
| 177 | 一个中心格点足以构造达到保证精度的局部矩阵 | Derivation in manuscript / 已收入推导 | [lem:fold](paper/sections/construct.tex#L14) [prop:project-center](paper/sections/construct.tex#L56) [prop:column](paper/sections/construct.tex#L98) Two cuts at the center, perturbation estimates and conditional choice of a column. / 中心两切口、扰动估计和条件选列。 |
| 178 | 逐步改变外场，直接构造单个中心芯 | Derivation in manuscript / 已收入推导 | [thm:follow](paper/sections/construct.tex#L165) [eq:field-step](paper/sections/construct.tex#L205) [cor:direct-read](paper/sections/construct.tex#L228) [eq:direct-p](paper/sections/construct.tex#L237) [eq:direct-m](paper/sections/construct.tex#L238) Continuation in activity, loss budget, direct readings and real operation count. / 活度步进、截断损失、直接读数和实数运算计数。 |
| 179 | 有理数构造和位复杂度 | Derivation in manuscript / 已收入推导 | [lem:rational-rotation](paper/sections/rational.tex#L9) [thm:bit](paper/sections/rational.tex#L72) [eq:rational-tail](paper/sections/rational.tex#L90) [eq:input-error](paper/sections/rational.tex#L201) Rational truncation, bit growth, accuracy and cost of real input. / 有理数截断、位长增长和实参数输入误差与代价。 |
| 180 | 二维正方格有场 Ising 的两矩阵公式与严格递增的压强级数 | Subsumed by another argument / 已合并 | [cor:positive-series](paper/sections/strict.tex#L141) [cor:m-limit](paper/sections/response.tex#L97) [cor:both-series](paper/sections/rational.tex#L219) [thm:bit](paper/sections/rational.tex#L72) [app:trials](paper/appendices/transfer.tex#L114) The two series, their finite errors and evaluation methods combine the preceding results. The saved trial has a separate certificate. / 汇合两个级数、有限维误差和求值方法，保存的试探另有证书。 |
| 181 | 把铁磁 Ising 的单点比值分解为收缩映射 | Derivation in manuscript / 已收入推导 | [eq:ports](paper/sections/scattering.tex#L44) [eq:scatter](paper/sections/scattering.tex#L64) [eq:delete](paper/sections/scattering.tex#L104) [thm:scattering](paper/sections/scattering.tex#L116) [eq:feedback](paper/sections/scattering.tex#L121) Shared passive bits, contractions, graph deletion and the commuting operator extension. / 共用被动位、收缩映射、图删点与交换算子延拓。 |
| 182 | 一次构造的回返算子与平面压强 | Derivation in manuscript / 已收入推导 | [thm:return](paper/sections/returns.tex#L29) [eq:resolvent](paper/sections/returns.tex#L34) [eq:mu-series](paper/sections/returns.tex#L40) [prop:cyclic](paper/sections/returns.tex#L82) [app:returns](paper/appendices/returns.tex#L1) Explicit return map, local limit, pressure, spin and isometry on the cyclic subspace. / 显式回返算子、局部极限、压强、磁化和循环子空间等距性。 |
| 183 | 由共享位的平方和分解控制远距离磁化响应 | Derivation in manuscript / 已收入推导 | [thm:agler](paper/sections/covariance.tex#L18) [eq:agler-cov](paper/sections/covariance.tex#L29) [lem:groups](paper/sections/covariance.tex#L77) [thm:distant](paper/sections/covariance.tex#L124) [eq:depth](paper/sections/covariance.tex#L151) Multivariate kernel, covariance and sum of remote responses on graphs of degree at most four. / 多元核、协方差及最大度数至多为四的图上的远点响应总和。 |
| 184 | 回返矩的无排列系数核验 | Derivation in manuscript / 已收入推导 | [prop:pinned](paper/sections/returns.tex#L117) [eq:pinned](paper/sections/returns.tex#L128) [app:returns](paper/appendices/returns.tex#L1) Pinned sets give an independent recurrence for the same moments, checked through order ten. / 固定自旋集合给出同一回返矩的独立递推，核验至十阶。 |
| 185 | 真实角密度谱与条带中心谱的定量比较 | Derivation in manuscript / 已收入推导 | [lem:swap](paper/sections/shift.tex#L25) [eq:plus-power](paper/sections/shift.tex#L88) [eq:period-power](paper/sections/shift.tex#L90) [eq:horizontal](paper/sections/shift.tex#L94) [cor:shift](paper/sections/shift.tex#L140) Mixed seam comparisons, shifted cuts and convergence to the Perron vector without inverse initial overlap. / 混合接缝、偏移切口和不含初始重叠倒数的主向量收敛界。 |
| 186 | 最优压强误差与真实角密度谱尾只差至多一个对数因子 | Derivation in manuscript / 已收入推导 | [thm:equivalence](paper/sections/equivalence.tex#L2) [prop:one-strip](paper/sections/equivalence.tex#L20) [eq:real-mix](paper/sections/equivalence.tex#L78) [eq:short-trace](paper/sections/equivalence.tex#L113) [eq:improved-rate](paper/sections/equivalence.tex#L179) [prop:block-fold](paper/sections/first.tex#L11) Comparison with the actual fourth-power density tail and a finite strip lower bound. A later block argument sharpens the upper constant. / 真实四次幂密度谱尾的比较与有限条带下界，多格点折叠进一步改进上界常数。 |

## 187–206　Boundary equations and transfer operators · 边界方程与转移算子

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 187 | 逐个矩阵维数确定真实压强和磁化的第一个误差项 | Derivation in manuscript / 已收入推导 | [prop:block-fold](paper/sections/first.tex#L11) [eq:missing](paper/sections/first.tex#L55) [thm:first](paper/sections/first.tex#L59) [eq:first-pressure](paper/sections/first.tex#L65) [eq:first-spin](paper/sections/first.tex#L67) [app:series](paper/appendices/series.tex#L1) Leading pressure and derivative errors at fixed dimension. The ratio to the tail also permits slow dimension growth. / 固定维数的压强误差和导数误差首项，与谱尾的比值结论还允许维数缓慢增长。 |
| 188 | 一组局部矩阵递推直接产生有场压强的精确系数 | Derivation in manuscript / 已收入推导 | [thm:series](paper/sections/series.tex#L48) [lem:series-space](paper/sections/series.tex#L72) [lem:insert](paper/sections/series.tex#L165) [eq:product-spectrum](paper/sections/series.tex#L249) [eq:series-leads](paper/sections/series.tex#L293) [app:series](paper/appendices/series.tex#L1) Local series algorithm, all lower orders, retained ranks and field operation count. / 局部级数算法、全部低阶系数、保留维数及域运算次数。 |
| 189 | 用有理数更新达到首个误差项 | Derivation in manuscript / 已收入推导 | [thm:squared-environment](paper/sections/series.tex#L322) [eq:lost-mass](paper/sections/series.tex#L365) [eq:first-trial](paper/sections/series.tex#L325) [app:series](paper/appendices/series.tex#L1) Squared environment construction at complete order cutoffs and separate coefficient checks. / 整阶截断处的环境平方构造及独立系数核验。 |
| 190 | 非零实场下半行算子方程的存在性和热力学读数 | Derivation in manuscript / 已收入推导 | [def:half](paper/sections/half.tex#L31) [prop:half-read](paper/sections/half.tex#L46) [thm:half-exists](paper/sections/half.tex#L140) [eq:column-tight](paper/sections/half.tex#L179) [lem:mixed-hs](paper/sections/half.tex#L96) Normalization, the scalar and spin, compactness of columns and surjectivity at equality. / 归一化、增长率与磁化、列的紧性和取等时的满射性。 |
| 191 | 半行算子解在同时换基下唯一 | Derivation in manuscript / 已收入推导 | [thm:half-unique](paper/sections/half.tex#L249) [eq:half-trial](paper/sections/half.tex#L272) [eq:half-compare](paper/sections/half.tex#L280) [eq:surface-half](paper/sections/half.tex#L254) Trace class and the gap give orthogonal equivalence, a sign freedom and common weighted moments. / 由迹类与谱隙得到正交等价、整体符号自由度和加权矩的共同极限。 |
| 192 | 三个正紧算子的三次方程及唯一热力学读数 | Derivation in manuscript / 已收入推导 | [def:cubic](paper/sections/cubic.tex#L8) [thm:cubic](paper/sections/cubic.tex#L27) [eq:half-rotate](paper/sections/cubic.tex#L43) [eq:cubic-isom](paper/sections/cubic.tex#L130) [ex:cubic-false](paper/sections/cubic.tex#L180) Rotation, reconstruction and fourth-power traces. A spurious branch survives separate injectivity. / 方盒旋转、重建与四次方迹。各算子单射仍有伪解。 |
| 193 | 不取环境本征向量的纯乘积递推 | Derivation in manuscript / 已收入推导 | [thm:words](paper/sections/words.tex#L61) [eq:words](paper/sections/words.tex#L17) [eq:word-annihilation](paper/sections/words.tex#L83) [eq:word-read](paper/sections/words.tex#L64) [cor:word-lift](paper/sections/words.tex#L169) [app:words](paper/appendices/series.tex#L53) Product modules, valid prime-field computation, real rank count and unique integer reconstruction. / 乘积列模、素数域计算的有效性、实数维数界与整数唯一重建。 |
| 194 | 用同一组矩同时约束压强与磁化 | Derivation in manuscript / 已收入推导 | [thm:schur](paper/sections/values.tex#L14) [eq:schur-M](paper/sections/values.tex#L37) [eq:schur-p](paper/sections/values.tex#L40) [prop:dyadic](paper/sections/values.tex#L64) [app:words](paper/appendices/series.tex#L53) Joint sharp endpoints for the positive-real-part class, integer integral bounds and a 47-moment evaluation. / 正实部函数类中的同时最优端点、整数积分误差界和 47 阶矩求值。 |
| 195 | 紧算子三次方程的全部解只相差正权直和 | Derivation in manuscript / 已收入推导 | [thm:cubic-class](paper/sections/cubic.tex#L201) [lem:cubic-overlap](paper/sections/cubic.tex#L228) [eq:cubic-end](paper/sections/cubic.tex#L242) [eq:cubic-mass](paper/sections/cubic.tex#L276) [eq:cubic-mix](paper/sections/cubic.tex#L295) With dense range the extra solutions are positive weighted direct sums. Only the reference pair needs a gap. / 有稠密值域时，额外解为正权直和。只用基准算子对的谱隙。 |
| 196 | 一个标量函数的角向递推与压强读数 | Derivation in manuscript / 已收入推导 | [thm:angular](paper/sections/angular.tex#L26) [eq:angular-Z](paper/sections/angular.tex#L81) [eq:angular-tail](paper/sections/angular.tex#L39) [eq:angular-slope](paper/sections/angular.tex#L46) [app:angular](paper/appendices/series.tex#L86) Finite sector identity, analytic uniqueness, the slope and truncation bounds with arithmetic checks. / 有限扇区恒等式、解析唯一性、斜率和截断界及算术核验。 |
| 197 | 从角向标量方程读出压强的孤立极点和下一谱端 | Derivation in manuscript / 已收入推导 | [lem:word-trace](paper/sections/kernels.tex#L13) [lem:letter-gap](paper/sections/kernels.tex#L73) [thm:ang-pole](paper/sections/kernels.tex#L115) [eq:ang-rate](paper/sections/kernels.tex#L122) [eq:ang-moment](paper/sections/kernels.tex#L148) The leading pole and exact error ratio for the half-row spectral edge. No bulk correlation identification is made. / 首极点与半行谱端给出的精确误差比，未与体内关联长度等同。 |
| 198 | 由标量函数的两个取值方式构造基本三元组 | Derivation in manuscript / 已收入推导 | [lem:word-padding](paper/sections/kernels.tex#L188) [thm:kernel-reconstruct](paper/sections/kernels.tex#L226) [eq:kernel-gram](paper/sections/kernels.tex#L267) [eq:kernel-pressure](paper/sections/kernels.tex#L248) [eq:kernel-test](paper/sections/kernels.tex#L291) Two padding limits reconstruct the irreducible triple. Finite word sets bound pressure from above. / 两种补零极限重建不可约三元组。有限字集给出压强上界。 |
| 199 | 连续正边界事件的孤立谱点与单个正根 | Derivation in manuscript / 已收入推导 | [lem:run-local](paper/sections/runs.tex#L25) [thm:run-atom](paper/sections/runs.tex#L110) [prop:run-kernel](paper/sections/runs.tex#L214) [thm:renewal](paper/sections/runs.tex#L259) [prop:run-cheb](paper/sections/runs.tex#L314) Boundary moments, the isolated atom, convergence past the positive root, truncation inequalities and the Chebyshev bound. / 边界矩、孤立原子、正根外的收敛余量、截断不等式和 Chebyshev 界。 |
| 200 | 端点绕行与正根截断的全部首项 | Derivation in manuscript / 已收入推导 | [lem:run-path](paper/sections/runs.tex#L73) [thm:run-leading](paper/sections/runs.tex#L350) [eq:run-covers](paper/sections/runs.tex#L356) [eq:run-coeff](paper/sections/runs.tex#L362) [eq:run-leading](paper/sections/runs.tex#L371) Shortest endpoint paths, interval covers, the tie at length four and the leading error at every fixed cutoff. / 端点最短路径、区间覆盖、长度四时的同阶贡献和任意固定截断的首项。 |
| 201 | 连续边界概率的矩阵列算法与有理数求根 | Superseded with explanation / 已修订 | [thm:run-matrix](paper/sections/runs.tex#L416) [app:runs](paper/appendices/runs.tex#L1) [eq:run-crt](paper/appendices/runs.tex#L14) [ex:run-cancel](paper/appendices/runs.tex#L32) [eq:run-direct](paper/appendices/runs.tex#L96) [eq:run-widths](paper/appendices/runs.tex#L108) The old verifier rejected vanishing leading residues. Corrected at q=1/10 modulo 29. Replay leaves all 24 stored ratios at q=1/2 unchanged. / 原程序误拒首项模素数消失的情形。用 q=1/10、模 29 修订核验。q=1/2 的 24 组原数据重算不变。 |
| 202 | 正根方程的短证明与有限条带复核 | Derivation in manuscript / 已收入推导 | [lem:run-local](paper/sections/runs.tex#L25) [thm:run-atom](paper/sections/runs.tex#L110) [eq:run-strip](paper/sections/runs.tex#L141) [thm:renewal](paper/sections/runs.tex#L259) Finite strip proof of the atom and root, independent of the compact equations and variational hierarchy. / 仅用有限条带证明谱原子和正根，不依赖紧算子方程与变分层级。 |
| 203 | 从连续正边界事件精确读出平面逆关联长度 | Derivation in manuscript / 已收入推导 | [lem:association](paper/sections/bulk.tex#L11) [lem:spin-chain](paper/sections/bulk.tex#L102) [thm:bulk-rate](paper/sections/bulk.tex#L163) [eq:edge-compare](paper/sections/bulk.tex#L253) [eq:edge-double](paper/sections/bulk.tex#L281) The half-plane edge, strip gaps, three ratios and the subleading half-row spectral edge give the axial bulk decay factor. / 贴边关联、条带谱隙、三个比值和半行次谱端均确定沿晶轴的体衰减因子。 |
| 204 | 贴边关联在体衰减率处仍可求和 | Derivation in manuscript / 已收入推导 | [eq:edge-loss](paper/sections/bulk.tex#L333) [thm:edge-sum](paper/sections/bulk.tex#L312) [eq:edge-integral](paper/sections/bulk.tex#L320) [cor:run-nonrational](paper/sections/bulk.tex#L369) Sequential pinning gives a convolution bound at the endpoint. Both Hankel forms are positive definite. The two generating functions are nonrational. / 依次固定自旋给出端点卷积界。两种 Hankel 型正定，两个生成函数均非有理。 |
| 205 | 正根方程的收敛半径与压力截断的精确衰减率 | Derivation in manuscript / 已收入推导 | [eq:shift-choice](paper/sections/radius.tex#L15) [thm:shift-radius](paper/sections/radius.tex#L23) [cor:shift-cases](paper/sections/radius.tex#L100) [thm:shift-error](paper/sections/radius.tex#L122) Exact radius for a sufficient shift, all three radius cases and the leading pressure error. No unconditional rate is assigned to zero shift. / 充分平移后的精确半径、三种半径判据和压强误差首项。未对零平移无条件指定衰减率。 |
| 206 | 双向压缩求任意点权矩形及一步压强 | Derivation in manuscript / 已收入推导 | [eq:rectangle](paper/sections/model.tex#L150) [thm:sweep](paper/sections/sweep.tex#L15) [eq:correct](paper/sections/sweep.tex#L110) [cor:sweep](paper/sections/sweep.tex#L128) [app:corners](paper/appendices/reproducibility.tex#L53) Arbitrary weights, two-sided compression, scalar precision and the local pressure ratio. / 任意权重、双向压缩、标量精度与局部压强比值。 |

## 207–221　Laurent inversion and zero-free regions · 反演与无零区

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 207 | 以压强为变量的单个 Laurent 方程 | Derivation in manuscript / 已收入推导 | [thm:inverse](paper/sections/inversion.tex#L15) [prop:divisibility](paper/sections/inversion.tex#L116) [eq:reverse](paper/appendices/reproducibility.tex#L36) Laurent equation, real branch, zero-field bound and integer factors. Entrywise positivity at all orders is not claimed here. / 反演、实分支、零场界和整系数因子，本节未断言全阶正性。 |
| 208 | 高温反演方程的几何收敛与弱场区间 | Derivation in manuscript / 已收入推导 | [thm:arc](paper/sections/weak.tex#L9) [eq:sector](paper/sections/weak.tex#L19) [eq:onsager](paper/sections/weak.tex#L125) [app:weak](paper/appendices/weak.tex#L1) [app:bernstein](paper/appendices/weak.tex#L9) [app:weak-root](paper/appendices/weak.tex#L64) Geometric tail at high temperature and a computable arc for q > 1/2. / 高温几何尾界及 q > 1/2 时可算的圆弧和弱场区间。 |
| 209 | 外部复核与高温磁化率的整数递推 | Derivation in manuscript / 已收入推导 | [prop:chi](paper/sections/weak.tex#L139) [eq:chi](paper/sections/weak.tex#L150) [app:chi](paper/appendices/weak.tex#L111) Series through 46. Comparison with the OEIS main entry covers 0–26. / 磁化率算至 46 阶，OEIS 主条目对照覆盖 0 至 26 阶。 |
| 210 | 已知前 N 个边界矩时的最优指数速度 | Derivation in manuscript / 已收入推导 | [thm:filter](paper/sections/filter.tex#L11) [thm:moment-obstruction](paper/sections/filter.tex#L79) [prop:run-filter](paper/sections/filter.tex#L149) [ex:filter](paper/sections/filter.tex#L206) Upper bound for exact Ising moments, worst-case lower bound for a larger class and sufficient polynomial degree. / 精确 Ising 矩的上界、较大测度类的最坏下界与多项式充分次数。 |
| 211 | 临界点反演系数的逐项渐近、差分和符号 | Derivation in manuscript / 已收入推导 | [eq:critical-input](paper/sections/critical.tex#L10) [thm:critical-asymptotic](paper/sections/critical.tex#L21) [eq:critical-modulus](paper/sections/critical.tex#L91) [eq:critical-contour](paper/sections/critical.tex#L101) [cor:critical-moments](paper/sections/critical.tex#L153) Odd-index asymptotics and fixed-order differences from a real-axis theorem. No effective sign threshold. / 由实轴定理推出奇数项和各固定阶差分的渐近，未给出有效符号阈值。 |
| 212 | 临界温度的一列代数方程与全场一致相对收敛 | Derivation in manuscript / 已收入推导 | [lem:elasticity](paper/sections/completion.tex#L19) [eq:complete-system](paper/sections/completion.tex#L68) [thm:uniform-critical](paper/sections/completion.tex#L90) [eq:uniform-eps](paper/sections/completion.tex#L201) [app:critical](paper/appendices/critical.tex#L1) [app:critical-numeric](paper/appendices/critical.tex#L136) Two powers and a uniform real-field limit. The certified finite root has no proved field-uniform numerical accuracy at 46. / 双分数幂与全实场一致极限。46 阶证书给出正根唯一性，未给出该阶一致误差的数值。 |
| 213 | 两个反向单调的函数和高低温的全场相对误差 | Derivation in manuscript / 已收入推导 | [thm:opposite](paper/sections/phases.tex#L8) [prop:free-chi](paper/sections/phases.tex#L79) [eq:uniform-E](paper/sections/phases.tex#L165) [thm:phase-uniform](paper/sections/phases.tex#L196) [app:phases](paper/appendices/phases.tex#L1) Noncritical, fixed-temperature bounds uniform over nonzero real fields. Includes the free-square endpoint and ten rational cases. / 非临界固定温度下对所有非零实场一致的界，包括自由方盒的端点和十组有理参数。 |
| 214 | 从局部张量独立生成反演方程的全部温度多项式 | Derivation in manuscript / 已收入推导 | [lem:coeffcap](paper/sections/weak.tex#L94) [thm:regenerate](paper/sections/regenerate.tex#L11) [eq:pressure-back](paper/sections/regenerate.tex#L60) [sec:regenerate-method](paper/sections/regenerate.tex#L89) [sec:regenerate-check](paper/sections/regenerate.tex#L140) Rectangle reconstruction through 13. Modular column calculation through 46. The cost bound uses rectangles. / 矩形复算到 13 阶，乘积列法模素数重建到 46 阶。代价界适用于矩形法。 |
| 215 | 临界反演的有限阶消项与一般矩阵证明 | Derivation in manuscript / 已收入推导 | [eq:mode-moments](paper/sections/completion.tex#L120) [eq:scaled-modes](paper/sections/completion.tex#L147) [eq:weighted-tail](paper/sections/completion.tex#L155) [thm:uniform-critical](paper/sections/completion.tex#L90) [app:critical-sign](paper/appendices/critical.tex#L62) [app:critical-numeric](paper/appendices/critical.tex#L136) Any fixed number of distinct rational nonintegral powers. Exact tail signs for two through five powers at N = 46. / 任意固定个互异的非整数有理幂。46 阶时对二至五项近似认证了尾项符号。 |
| 216 | 由匹配多项式给出复场无零区的大小一致界 | Derivation in manuscript / 已收入推导 | [thm:matching](paper/sections/matching.tex#L21) [lem:matching-stable](paper/sections/matching.tex#L50) [lem:godsil](paper/sections/matching.tex#L159) [prop:matching-sector](paper/sections/matching.tex#L191) [eq:mixed-upper](paper/sections/matching.tex#L197) All finite simple graphs, including a mixed-parameter bound and the multivariate field region. / 任意有限简单图，含混合参数上界及多变量场无零区。 |
| 217 | 逐点改变局部张量的反向根界 | Derivation in manuscript / 已收入推导 | [lem:diagonal-bound](paper/sections/matching.tex#L94) [eq:turn](paper/sections/matching.tex#L257) [eq:turn-sign](paper/sections/matching.tex#L312) [cor:plane-edge](paper/sections/matching.tex#L330) [app:matching](paper/appendices/matching.tex#L1) Opening one zero parameter at a time for maximum degree four and t at most 1/60. Free-square limit uses Jiang and Newman. / 最大度四、t 不超过 1/60 时逐点从零改变参数，自由方盒极限引用 Jiang 与 Newman。 |
| 218 | 反演多项式、零点谱矩与匹配树上的闭游走 | Derivation in manuscript / 已收入推导 | [prop:angular-moments](paper/sections/moments.tex#L19) [lem:temp-jet](paper/sections/moments.tex#L85) [thm:walk-star](paper/sections/moments.tex#L146) [cor:walk-numbers](paper/sections/memory.tex#L151) [app:walks](paper/appendices/walks.tex#L1) Zero moments, matching returns, dimer check and a signed minor for the lower edge bound. / 零点矩、匹配闭游走、二聚体核对与谱端下界的主子式。 |
| 219 | 二聚体极限之外的首个温度修正 | Derivation in manuscript / 已收入推导 | [lem:temp-jet](paper/sections/moments.tex#L85) [thm:walk-star](paper/sections/moments.tex#L146) [eq:walk-columns](paper/sections/moments.tex#L246) [cor:walk-numbers](paper/sections/memory.tex#L151) [app:walks](paper/appendices/walks.tex#L1) Three-leaf deletions and the first derivative of every normalized moment. / 三叶星删除及各阶归一化矩的一阶导数。 |
| 220 | 自避路径的有限记忆和可复验的 Lee–Yang 无零区 | Derivation in manuscript / 已收入推导 | [thm:memory-norm](paper/sections/memory.tex#L25) [thm:memory-arc](paper/sections/memory.tex#L91) [cor:walk-numbers](paper/sections/memory.tex#L151) [app:walks](paper/appendices/walks.tex#L1) Finite path memory, convergence at zero coupling and seven certified support bounds. / 有限路径记忆、零耦合收敛与七组谱支撑界。 |
| 221 | 给定有限个反演多项式和一个无零区的全实场相对精度 | Derivation in manuscript / 已收入推导 | [lem:interior](paper/sections/quadrature.tex#L36) [thm:quadrature](paper/sections/quadrature.tex#L76) [prop:quad-width](paper/sections/quadrature.tex#L150) [prop:quad-pressure](paper/sections/quadrature.tex#L212) [app:quad](paper/appendices/quadrature.tex#L1) [app:quad-table](paper/appendices/quadrature.tex#L73) Extremal rational rules for a moment class, field-uniform widths and rounded pressure integration. / 矩约束下的极值有理求积、全场相对宽度及压强积分舍入。 |

## 222–234　Positive chain representations · 正权链表示

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 222 | 低温磁化在整个场活度圆周上的系数界 | Derivation in manuscript / 已收入推导 | [lem:perimeter](paper/sections/contours.tex#L90) [lem:area-count](paper/sections/contours.tex#L201) [thm:contour-rate](paper/sections/contours.tex#L270) [eq:circle-density](paper/sections/contours.tex#L285) [app:contour-count](paper/appendices/contours.tex#L1) Nested contours, area-resolved walks and stretched exponential decay for q below 2/7. / 嵌套轮廓、分面积游走与 q 小于 2/7 时的伸展指数衰减。 |
| 223 | 显式余项和整个正实场的磁化、磁化率及曲率 | Derivation in manuscript / 已收入推导 | [app:contour-tail](paper/appendices/contours.tex#L52) [eq:contour-long](paper/appendices/contours.tex#L103) [thm:cold-response](paper/sections/cold_response.tex#L13) [eq:cold-integrals](paper/sections/cold_response.tex#L26) [eq:cold-absolute](paper/sections/cold_response.tex#L89) Four tails, field derivatives through curvature and two integrated low-temperature responses. / 四组余项、直到曲率的场导数与两种积分响应。 |
| 224 | 低温有场正方格磁化的正权一维链表示 | Derivation in manuscript / 已收入推导 | [thm:chain-positive](paper/sections/chains.tex#L31) [lem:chain-moments](paper/sections/chains.tex#L46) [prop:chain-series](paper/sections/chains.tex#L173) [cor:chain-differences](paper/sections/chains.tex#L208) [cor:chain-bernstein](paper/sections/chains.tex#L233) [app:chain-slope](paper/appendices/chains.tex#L1) Positive density and atom, Abel inversion, chain series and all orders of response for q at most 1/4. / q 不超过 1/4 时的正密度、原子、Abel 反演、链级数和全阶响应。 |
| 225 | 用反演多项式排除高温的正权链表示 | Derivation in manuscript / 已收入推导 | [prop:chain-minors](paper/sections/chain_exclusion.tex#L8) [app:chain-obstruction](paper/appendices/chains.tex#L113) Integer signs for three moment determinants preclude a common probability for q at least 0.570813. / 三个矩行列式的整数符号排除 q 至少为 0.570813 时的共用概率测度。 |
| 226 | 用 36 阶重建同一低温定理，避免依赖第 37 至 46 阶 | Derivation in manuscript / 已收入推导 | [thm:four-strips](paper/sections/strips.tex#L22) [lem:chain-slope](paper/sections/chains.tex#L82) [app:chain-slope](paper/appendices/chains.tex#L1) [eq:shell-parseval](paper/appendices/chains.tex#L80) Degree 36 from four strips, with a Parseval tail and a uniform density lower bound. / 四条带重建 36 阶，以 Parseval 尾界得到密度一致下界。 |
| 227 | 一条同时满足零场压强、自发磁化和 46 阶强场数据的正权链公式 | Derivation in manuscript / 已收入推导 | [thm:anchor](paper/sections/anchor.tex#L24) [eq:anchor-errors](paper/sections/anchor.tex#L124) One degree-48 pressure approximation with a positive chain law, both endpoint constraints and uniform relative error bounds. / 同时满足零场两项约束的 48 次压强近似、正权链测度与一致相对误差界。 |
| 228 | 从低温正权链到高温磁化率的全阶约束 | Derivation in manuscript / 已收入推导 | [prop:majority-Jensen](paper/sections/majority.tex#L214) [prop:majority-finite](paper/sections/majority.tex#L247) [eq:majority-step](paper/sections/majority.tex#L24) [prop:majority-tail](paper/sections/majority.tex#L175) [cor:majority-sign](paper/sections/majority.tex#L157) Direct derivative signs on two ranges, 1081 integer coefficients and a path certificate. The finite graph argument extends the signs to all temperatures. / 两段温区的直接导数证明、1081 个整数系数及路径证书。有限图论证把符号结论推至所有温度。 |
| 229 | 正边界配分函数的复场无零区与磁化的全阶导数界 | Derivation in manuscript / 已收入推导 | [thm:pin-clustering](paper/sections/clustering.tex#L45) [thm:pin-disk](paper/sections/pinning.tex#L16) [thm:pin-Gevrey](paper/sections/pinning.tex#L113) [eq:pin-local](paper/sections/pinning.tex#L128) [prop:pin-scale](paper/sections/surface.tex#L9) Complex polydisk for a finite plus domain, uniform Gevrey bounds, local coefficient error and the inverse-size scale of zeros. / 全正外边界有限区域的复多圆盘、一致 Gevrey 界、局部系数误差与最近零点尺度。 |
| 230 | 有序相正边界方盒的最近复场零点与零场展开 | Derivation in manuscript / 已收入推导 | [eq:surface-constant](paper/sections/surface.tex#L55) [thm:surface](paper/sections/surface.tex#L66) [eq:surface-real](paper/sections/surface.tex#L110) [eq:surface-moments](paper/sections/surface.tex#L137) [eq:surface-expansion](paper/sections/surface.tex#L82) Ordered plus squares at field w/L. Surface limit from Kotecký and Medveď, Gaussian convergence on compact sets and scaled zeros. / 有序相正边界方盒在 w/L 场下的紧集高斯极限及缩放零点，使用 Kotecký 与 Medveď 的实场表面极限。 |
| 231 | 从强场系数同时求全部实场的磁化、磁化率与压强 | Derivation in manuscript / 已收入推导 | [thm:field-filter](paper/sections/field_filter.tex#L28) [cor:field-rate](paper/sections/field_filter.tex#L114) Binomial filter with endpoint correction, derivatives, eight relative bounds and the cost of the sufficient order. / 端点校正的二项滤波、导数、八个相对界和充分阶数的计算规模。 |
| 232 | 临界温度的显式磁化、压强与磁化率近似及全实场相对收敛 | Derivation in manuscript / 已收入推导 | [thm:moment-critical](paper/sections/moment_limits.tex#L193) [thm:critical-field](paper/sections/critical_field.tex#L55) [prop:critical-field-signs](paper/sections/critical_field.tex#L152) [app:critical-field](paper/appendices/critical_field.tex#L1) [thm:majority](paper/sections/majority.tex#L51) Critical moments, six uniform relative limits and sign certificates for three approximants. The true coefficient signs follow separately from the majority law. / 临界矩、六项一致相对极限和三条近似曲线的符号证书。真实系数符号另由多数规则证明。 |
| 233 | 一维链表示的文献对照与虚场对数矩给出的排除区 | Derivation in manuscript / 已收入推导 | [sec:chains](paper/sections/chains.tex#L1) [lem:chain-log](paper/sections/chain_exclusion.tex#L65) [thm:chain-exclusion](paper/sections/chain_exclusion.tex#L136) [app:chain-obstruction](paper/appendices/chains.tex#L113) Chain precedent and a log-moment exclusion from q = 0.56054 up to 1 (excluded). / 链表示的文献先例及 0.56054 ≤ q < 1 时的对数矩排除。 |
| 234 | 非临界磁化与强场谱矩的双向渐近 | Derivation in manuscript / 已收入推导 | [thm:moment-expansion](paper/sections/moment_limits.tex#L21) [cor:moment-ordered](paper/sections/moment_limits.tex#L139) [prop:moment-disordered](paper/sections/moment_limits.tex#L165) [thm:moment-critical](paper/sections/moment_limits.tex#L193) [thm:majority](paper/sections/majority.tex#L51) One-sided field data determine the large moments with explicit error. Fixed-order differences and omitted probability mass in all three regimes. / 单侧场数据给出带显式误差的大阶矩。三个温区的固定阶差分与未计概率质量。 |

## 235–250　Magnetic response and finite moments · 磁响应与有限矩

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 235 | 任意有限铁磁图在强场端的逐项关联不等式 | Derivation in manuscript / 已收入推导 | [thm:replicas](paper/sections/replicas.tex#L31) [eq:replica-U](paper/sections/replicas.tex#L106) [eq:replica-B](paper/sections/replicas.tex#L109) [cor:replica-powers](paper/sections/replicas.tex#L181) [thm:replica-polynomials](paper/sections/replicas.tex#L197) [cor:replica-integers](paper/sections/replicas.tex#L268) Finite-graph response, deletion and bond monotonicity order by order. Multivariate degree bounds and regular-graph integrality. / 有限图响应、删点比和耦合的逐阶单调性，多变量次数界与正则图整性。 |
| 236 | 所有温度的磁化正权展开及其权重分布 | Derivation in manuscript / 已收入推导 | [lem:majority-kernels](paper/sections/majority.tex#L15) [thm:majority](paper/sections/majority.tex#L51) [eq:majority-lower](paper/sections/majority.tex#L74) [cor:majority-sign](paper/sections/majority.tex#L157) [prop:majority-tail](paper/sections/majority.tex#L175) Unique majority law with strict weights, stochastic ordering, response signs and tails at every temperature. / 所有温度下的唯一多数规则分布、严格正权重、随机序、响应符号和余项。 |
| 237 | 用一张与温度、场均无关的有理数表计算实场磁化与压强 | Derivation in manuscript / 已收入推导 | [thm:bernstein](paper/sections/bernstein.tex#L9) [prop:bernstein-sampling](paper/sections/bernstein.tex#L100) [prop:bernstein-survival](paper/sections/bernstein.tex#L153) [cor:bernstein-response](paper/sections/bernstein.tex#L200) Rational coordinates, order elevation, two sampling laws, survival and a joint response inequality. / 有理坐标、升阶、两种抽样律、存活概率与联合响应不等式。 |
| 238 | 压强增量控制任意方向的两点关联衰减 | Derivation in manuscript / 已收入推导 | [lem:pressure-delete](paper/sections/pressure_correlation.tex#L9) [thm:pressure-correlation](paper/sections/pressure_correlation.tex#L41) [cor:pressure-decay](paper/sections/pressure_correlation.tex#L116) [cor:pressure-chi](paper/sections/pressure_correlation.tex#L155) Pressure factor in every displacement, directional decay in the logarithmic field variable and a susceptibility bound. / 各位移关联中的压强因子、对数场变量中的方向衰减与磁化率界。 |
| 239 | 二重覆盖的强场系数比较与压强修正 | Derivation in manuscript / 已收入推导 | [thm:cover-ratio](paper/sections/covers.tex#L21) [eq:cover-root](paper/sections/covers.tex#L33) [cor:cover-pressure](paper/sections/covers.tex#L137) Ratio comparison for towers of double covers. Rooted comparison below the two-cycle threshold only, leaving the general cases open. / 二重覆盖复合的比值比较。单点比较限于双圈阈值以下，一般情形未解决。 |
| 240 | 借助零场解控制一个正方环面的实场压强误差 | Derivation in manuscript / 已收入推导 | [lem:torus-zero](paper/sections/torus.tex#L8) [thm:torus-error](paper/sections/torus.tex#L124) [eq:torus-p](paper/sections/torus.tex#L134) [eq:torus-M](paper/sections/torus.tex#L140) Single-square enclosures, zero-field twist selection and leading strong-field error. / 单个方形环面的区间、零场扭转符号选择与强场误差首项。 |
| 241 | 不用预存系数的局部正项递推 | Derivation in manuscript / 已收入推导 | [thm:growth](paper/sections/growth.tex#L41) [eq:growth-U](paper/sections/growth.tex#L50) [prop:triangle-failure](paper/sections/growth.tex#L177) [thm:chain-positive](paper/sections/chains.tex#L31) [thm:majority](paper/sections/majority.tex#L51) Finite positive recursion, locality, truncation, chain moments and a failed coefficient triangle inequality with the exact counterexample. / 局部正项递推、截断、链矩及逐系数三角不等式的精确反例。 |
| 242 | 从饱和磁化出发的删边方程及全实场可解性 | Derivation in manuscript / 已收入推导 | [thm:evolution](paper/sections/evolution.tex#L30) [eq:evolution-cap](paper/sections/evolution.tex#L35) [cor:evolution-error](paper/sections/evolution.tex#L133) Countable Volterra system, admissibility, clipped extension, uniqueness and errors for iteration with exact integrals. / 可数 Volterra 方程、允许解类、截断延拓、唯一性和精确积分下的迭代误差。 |
| 243 | 逐键凸性、独立稀释及压强和磁化的误差 | Derivation in manuscript / 已收入推导 | [lem:random-edge](paper/sections/random_edges.tex#L10) [thm:random-edge](paper/sections/random_edges.tex#L42) [cor:random-square](paper/sections/random_edges.tex#L118) Single-bond derivatives, independent dilution and effective coupling at a fixed real field. / 单键各阶导数、独立稀释和固定实场的有效耦合。 |
| 244 | 磁化对温度参数的全场一致连续性 | Part of the argument / 部分收入 | [lem:thermal-zero](paper/sections/thermal.tex#L11) [thm:thermal](paper/sections/thermal.tex#L73) [sec:thermal-conditional](paper/sections/thermal.tex#L177) [prop:thermal-conditional](paper/sections/thermal.tex#L202) Uniform modulus and mixed derivatives with logarithms. Their conditional improvements require the local bond and specific heat estimates under review in 049, 051 and 052. / 含对数的连续模和混合导数界。去对数加强依赖待核对的 049、051、052 局部键能与比热估计。 |
| 245 | 局部权重表在临界窗口中的极限及截断误差 | Part of the argument / 部分收入 | [thm:table-rate](paper/sections/critical_table.tex#L9) [lem:table-inversion](paper/sections/critical_table.tex#L59) [cor:table-amplitude](paper/sections/critical_table.tex#L120) [prop:table-truncate](paper/sections/critical_table.tex#L165) [eq:table-assumption](paper/sections/critical_table.tex#L203) [prop:table-profile](paper/sections/critical_table.tex#L212) [cor:table-max](paper/sections/critical_table.tex#L280) Critical rational column and worst truncation orders proved. The full profile and scaled maxima use the explicit two-parameter hypothesis linked to 056. / 临界有理列和最坏截断阶已证明。完整过渡函数和缩放极值依赖 056 涉及的双参数假设。 |
| 246 | 连通分量的正权积分、体积尾及临界障碍 | Derivation in manuscript / 已收入推导 | [thm:component-tail](paper/sections/components.tex#L14) [eq:component-decay](paper/sections/components.tex#L57) [prop:component-critical](paper/sections/components.tex#L87) Positive integrals, tails by first-component size and critical obstruction. Deletion ratios inside the retained terms are exact. / 正权积分、按首个分量大小计算的尾界及临界障碍。假设保留项内部删点比精确。 |
| 247 | 零场压强给出的多数规则权重约束及其最优界 | Derivation in manuscript / 已收入推导 | [thm:envelope](paper/sections/envelopes.tex#L41) [prop:envelope-weak](paper/sections/envelopes.tex#L84) [app:fields](paper/appendices/fields.tex#L1) Extrema with the zero-field pressure fixed, weak-field inequalities and outward-rounded evaluation. / 固定零场压强的极值、弱场不等式与向外舍入求值。 |
| 248 | 临界弱场下，多数规则的有限阶数据能决定多少 | Derivation in manuscript / 已收入推导 | [thm:critical-width](paper/sections/critical_width.tex#L9) [eq:critical-width-location](paper/sections/critical_width.tex#L41) [eq:critical-width-pressure](paper/sections/critical_width.tex#L71) Relative widths at criticality in the relaxed class of majority laws. The lower bounds apply only to this class. / 临界多数规则放宽类的相对宽度，下界仅针对该类。 |
| 249 | 同一个有限多项式同时逼近压强、磁化和磁化率 | Derivation in manuscript / 已收入推导 | [thm:folding](paper/sections/folding.tex#L23) [cor:folding-order](paper/sections/folding.tex#L73) [eq:fields-compare](paper/appendices/fields.tex#L80) A pressure polynomial with two derivative bounds, a sufficient order using spectral positivity and four critical width comparisons. / 压强多项式及两阶导数界、谱正性给出的充分阶数与四组临界宽度比较。 |
| 250 | 有限个 Lee–Yang 谱矩决定的磁化与磁化率联合区域 | Derivation in manuscript / 已收入推导 | [thm:joint](paper/sections/joint.tex#L15) [cor:joint-schur](paper/sections/joint.tex#L80) [prop:joint-box](paper/sections/joint.tex#L131) [eq:fields-joint](paper/appendices/fields.tex#L117) Joint magnetization and susceptibility region over a moment class, singular inputs, parameter intervals and rational checks. / 矩约束类的磁化与磁化率联合区域、奇异输入、参数区间及有理数核对。 |

## 251–268　Anisotropic expansions · 各向异性展开

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 251 | 将反演方程分解为三个非负整数指标 | Derivation in manuscript / 已收入推导 | [thm:directional](paper/sections/directional.tex#L27) [eq:dir-support](paper/sections/directional.tex#L92) [prop:dir-rectangle](paper/sections/directional.tex#L159) [app:directional](paper/appendices/directional.tex#L1) Integral three-index inverse, support, convergence in total order and two anisotropic rectangle algorithms. / 三指标反演的整数性与支撑、按总阶收敛及两种各向异性矩形算法。 |
| 252 | 固定一个方向的阶数，把另一方向全部长度求和 | Derivation in manuscript / 已收入推导 | [lem:rod-strip](paper/sections/rods.tex#L22) [thm:rod-rational](paper/sections/rods.tex#L65) [cor:rod-columns](paper/sections/rods.tex#L133) [eq:rod-four](paper/sections/rods.tex#L172) [lem:directional-disk](paper/sections/complex_bonds.tex#L8) Fixed transverse order, rational generation and eventual quasi-polynomials. The strip identities extend at fixed order to the open activity disk. / 固定横截面阶数的有理生成、最终准多项式与条带恒等式在活度圆盘中的延拓。 |
| 253 | 反演函数的整圈最近极点及留数 | Derivation in manuscript / 已收入推导 | [thm:rod-poles](paper/sections/rod_poles.tex#L7) [cor:rod-asymptotic](paper/sections/rod_poles.tex#L131) [lem:rod-linearize](paper/sections/rod_independence.tex#L9) [thm:rod-independence](paper/sections/rod_independence.tex#L47) Closest poles for both series, eventual positivity at fixed transverse order and differential exclusions for stated independent parameters. / 两种级数的最近极点、固定横截面阶数下的最终正性以及指定独立变量下的微分关系限制。 |
| 254 | 反演系数靠近最大次数的一整段显式解 | Derivation in manuscript / 已收入推导 | [thm:inverse-band](paper/sections/inverse_band.tex#L15) [cor:inverse-degree](paper/sections/inverse_band.tex#L118) [app:high-area](paper/appendices/high_area.tex#L1) [eq:band-correct](paper/appendices/high_area.tex#L48) Explicit positive band and exact degrees. Direct proof from the pressure coefficients, a pole calculation, a counterexample outside the range and shape counts. / 系数正性区间与精确次数，压强系数直接证明、极点计算、越界反例及形状计数。 |
| 255 | 从单方向冻结出发的收敛展开与反演方程 | Derivation in manuscript / 已收入推导 | [lem:directional-disk](paper/sections/complex_bonds.tex#L8) [thm:rod-direct](paper/sections/complex_bonds.tex#L100) [thm:rod-resum](paper/sections/rod_resum.tex#L18) [prop:rod-bracket](paper/sections/rod_resum.tex#L90) [app:rod-trial](paper/appendices/directional.tex#L58) Complex-coupling zero exclusion, error bounds for physical and inverse expansions and verified root brackets. / 复耦合无零域、物理与反演展开的误差界及根区间。 |
| 256 | 有场压强低温多项式的第二项与首个多团修正 | Derivation in manuscript / 已收入推导 | [thm:area](paper/sections/high_area.tex#L16) [eq:area-two](paper/sections/high_area.tex#L130) [thm:area-diag](paper/sections/area_diagonal.tex#L22) [cor:area-asymptotic](paper/sections/area_diagonal.tex#L84) [app:high-area](paper/appendices/high_area.tex#L1) Two-direction high-area coefficients, the first multiple return and the diagonal correction. The reversed-polynomial asymptotic uses the cited absolute cluster bound. / 大面积双方向系数、首次多回返与合并方向后的修正，倒序多项式渐近使用所引绝对团权界。 |
| 257 | 分方向压强展开的最小分母 | Derivation in manuscript / 已收入推导 | [thm:axis-den](paper/sections/axis_poles.tex#L17) [lem:axis-invert](paper/sections/axis_poles.tex#L49) [lem:axis-gaps](paper/sections/axis_poles.tex#L102) [prop:axis-upper](paper/sections/axis_poles.tex#L153) [prop:axis-projection](paper/sections/axis_poles.tex#L227) [app:axis](paper/appendices/axis.tex#L1) Exact directional denominator, inversion, multiple-resonance bound and leading projection. / 分方向最简分母、反演、多重共振上界及首项投影。 |
| 258 | 多段共振的一维粒子公式及其非零性 | Derivation in manuscript / 已收入推导 | [thm:axis-walk](paper/sections/axis_walk.tex#L15) [prop:axis-nonzero](paper/sections/axis_walk.tex#L240) [app:axis](paper/appendices/axis.tex#L1) Finite particle formula and noncancellation for every ordinary branch. / 有限粒子公式及全部普通分支的不抵消证明。 |
| 259 | 两个与真空同阶混合的极点 | Derivation in manuscript / 已收入推导 | [prop:axis-one](paper/sections/axis_exception.tex#L8) [prop:axis-two](paper/sections/axis_exception.tex#L94) [app:axis](paper/appendices/axis.tex#L1) Two vacuum resonances, strict sign from interval conflicts and highest pole from the five-site block. / 两个真空共振、区间冲突给出的严格符号及五位置块给出的最高极点。 |
| 260 | 任意长度系数的最短线性递推与整数重建 | Derivation in manuscript / 已收入推导 | [thm:axis-recurrence](paper/sections/axis_recurrence.tex#L10) [prop:axis-height](paper/sections/axis_recurrence.tex#L78) [cor:axis-crt](paper/sections/axis_recurrence.tex#L142) [prop:axis-diag](paper/appendices/axis_recurrence.tex#L21) [app:axis-recurrence](paper/appendices/axis_recurrence.tex#L1) Least run-index recurrence and dimension, integer lifting with explicit height, and diagonal coefficients through order 17. / 段数最短递推及维数、整数提升显式界与到十七阶的各向同性系数。 |
| 261 | 用有限长度相减与带权外幂切割生成有场压强 | Derivation in manuscript / 已收入推导 | [thm:axis-filter](paper/sections/axis_sweep.tex#L13) [thm:axis-cut](paper/sections/axis_sweep.tex#L102) [cor:axis-cost](paper/sections/axis_sweep.tex#L170) [app:axis-recurrence](paper/appendices/axis_recurrence.tex#L1) Finite length cancellation, flip-count minor bound, bit complexity for modular reconstruction and two marked derivatives. / 有限长度相消、翻转计数子式界、模重建位复杂度及两阶带计数导数。 |
| 262 | 给定极点后，冷轴分子还剩多少个系数 | Superseded with explanation / 已修订 | [prop:freedom-dim](paper/sections/numerator_freedom.tex#L84) [eq:freedom-correction](paper/sections/numerator_freedom.tex#L134) [lem:freedom-bridge](paper/sections/numerator_freedom.tex#L175) [prop:freedom-angular](paper/sections/numerator_freedom.tex#L233) [tab:freedom](paper/sections/numerator_freedom.tex#L308) The reflected area bound needs the reduced vertical degree. Polygon support implies the corrected bound, leaving the counts unchanged. The last column is only an upper bound. / 反射面积界须用缩小后的竖向次数，多边形限制已蕴含修正界，计数不变。末列只给上界。 |
| 263 | 把外场放入局部张量后的双方向展开 | Derivation in manuscript / 已收入推导 | [prop:loop-physical](paper/sections/loop_variables.tex#L12) [thm:loop-height](paper/sections/loop_variables.tex#L145) [cor:loop-fixed-height](paper/sections/loop_variables.tex#L201) [app:loop](paper/appendices/loop.tex#L1) Exact vertex change and loop support, finite strip extraction and fixed-height rational series. / 顶点变量精确变换、环支撑、有限条带提取和固定高度有理级数。 |
| 264 | 环展开的最简分母与一维粒子矩 | Derivation in manuscript / 已收入推导 | [thm:loop-den](paper/sections/loop_poles.tex#L18) [lem:loop-divisor](paper/sections/loop_poles.tex#L40) [lem:loop-schur](paper/sections/loop_poles.tex#L88) [lem:loop-amplitude](paper/sections/loop_poles.tex#L165) [app:loop](paper/appendices/loop.tex#L1) Reduced cyclotomic denominator, independent-row cost, merger and consecutive-block amplitude. / 最简分圆分母、独立行代价、合并及连续块振幅。 |
| 265 | 极点最高次系数随阶数的增长率 | Derivation in manuscript / 已收入推导 | [thm:loop-xxz](paper/sections/loop_xxz.tex#L11) [eq:loop-growth](paper/sections/loop_xxz.tex#L24) [eq:loop-atom](paper/sections/loop_xxz.tex#L28) Growth rate, endpoint mass and Abel limit of auxiliary particle returns. / 辅助粒子回返的增长率、端点质量与 Abel 极限。 |
| 266 | 正实场的求和与两个可计算的余项界 | Derivation in manuscript / 已收入推导 | [lem:loop-lens](paper/sections/loop_lens.tex#L16) [thm:loop-pressure](paper/sections/loop_lens.tex#L80) [thm:loop-M](paper/sections/loop_lens.tex#L175) [thm:loop-disk](paper/sections/loop_disk.tex#L2) [cor:loop-tail-M](paper/sections/loop_disk.tex#L82) [prop:loop-height](paper/sections/loop_disk.tex#L123) [app:loop](paper/appendices/loop.tex#L1) Positive-field continuation and derivative bounds, direct disk, integer heights and explicit cases of good and poor precision. / 正场延拓与导数界、直接圆盘、整数高度以及精度良好和失效的样本。 |
| 267 | 环展开的有限长度相减与带权张量切割 | Derivation in manuscript / 已收入推导 | [thm:loop-sweep](paper/sections/loop_sweep.tex#L12) [eq:loop-filter](paper/sections/loop_sweep.tex#L8) [eq:loop-correct](paper/sections/loop_sweep.tex#L107) Exact finite-length cancellation and weighted minors for the loop transfer, with reduced scalar precision and a seventh-order comparison. / 环转移的有限长度相消及带权子式，含双向截断与七阶比较。 |
| 268 | 固定温度后，磁化曲线的微分方程限制 | Derivation in manuscript / 已收入推导 | [thm:mixed-specialize](paper/sections/mixed_derivatives.tex#L163) [prop:loop-independence](paper/sections/mixed_derivatives.tex#L233) Mixed derivatives restricted at transcendental exponential parameters and loop germs at fixed positive w. No conclusion at the critical specialization. / 指数参数超越时的混合导数特化及固定正 w 的环展开函数芽，临界特化未判定。 |

## 269–285　Resonances and differential relations · 共振与微分关系

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 269 | 连通自旋对易子的最短长度 | Derivation in manuscript / 已收入推导 | [thm:spin-cost](paper/sections/spin_cost.tex#L18) [eq:spin-parity](paper/sections/spin_cost.tex#L127) [app:spin](paper/appendices/spin.tex#L1) Exact field and bond counts for nested Pauli brackets, equality support and a separate shortest-path calculation. / 嵌套 Pauli 对易子的精确场键计数、取等支撑与独立最短路计算。 |
| 270 | 每一个场次数的分母上界与最高次项 | Derivation in manuscript / 已收入推导 | [lem:spin-diagonal](paper/sections/spin_selection.tex#L48) [thm:spin-selection](paper/sections/spin_selection.tex#L18) [cor:spin-jet](paper/sections/spin_selection.tex#L263) [app:spin](paper/appendices/spin.tex#L1) Pole bounds by loop field degree, the leading endpoint sum and a finite-field reconstruction through order twelve. / 环场次数的极点界、端点首项和与十二阶有限域重建。 |
| 271 | 一次场插入与奇数粒子极点的精确权重 | Derivation in manuscript / 已收入推导 | [thm:spin-odd](paper/sections/spin_odd.tex#L20) [lem:spin-minor](paper/sections/spin_odd.tex#L157) [eq:spin-resolvent](paper/sections/spin_odd.tex#L225) [app:spin](paper/appendices/spin.tex#L1) The first pole and leading multiplier of each odd root order for the directionally expanded susceptibility. / 磁化率方向展开对应各奇数阶单位根的首次极点和最高阶乘子。 |
| 272 | 两次场插入与四阶磁响应的一族极点 | Derivation in manuscript / 已收入推导 | [thm:spin-even](paper/sections/spin_even.tex#L10) [lem:spin-effective](paper/sections/spin_even.tex#L61) [lem:spin-pair](paper/sections/spin_even.tex#L183) [eq:spin-pair-weight](paper/sections/spin_even.tex#L376) [app:spin-even](paper/appendices/spin.tex#L78) Fourth derivative for roots of order divisible by four. Includes analytic basis matching, complementary minors and signed checks. / 阶数为四的倍数时的四阶场导数，含解析基匹配、互补子式及带符号核验。 |
| 273 | 二阶和四阶场响应之间有无有限阶代数微分关系 | Derivation in manuscript / 已收入推导 | [thm:spin-independence](paper/sections/spin_independence.tex#L16) [eq:spin-linear](paper/sections/spin_independence.tex#L48) Joint independence of mixed derivatives of the second and fourth field responses, with separate axes and transcendental specializations. / 独立耦合及超越参数特化下二阶与四阶场响应的混合导数联合独立。 |
| 274 | 物理场响应的方向分母、奇偶消去与整数复算 | Derivation in manuscript / 已收入推导 | [thm:physical-orders](paper/sections/spin_physical.tex#L7) [prop:physical-odd](paper/sections/spin_physical.tex#L103) [cor:physical-four](paper/sections/spin_physical.tex#L155) [prop:physical-complexity](paper/sections/spin_physical.tex#L188) [app:spin-physical](paper/appendices/spin.tex#L111) Physical pole bounds and exact linear response orders away from the two real roots. Integer rectangle reconstruction and a separate fixed-order complexity proof. / 物理极点界、实根外线性响应的精确极点阶、整系数矩形重建与固定阶复杂度证明。 |
| 275 | 用场次数分辨极点，对一般非零场增加约束 | Derivation in manuscript / 已收入推导 | [eq:spin-layer](paper/sections/spin_filter.tex#L19) [prop:spin-layers](paper/sections/spin_filter.tex#L31) [eq:spin-dimension](paper/sections/spin_filter.tex#L100) Layerwise upper bounds with matched loop amplitudes and optional prescribed physical derivatives. A positive upper bound gives no existence result. / 匹配环振幅并可附加物理导数数据时的逐层维数上界，正上界不蕴含存在性。 |
| 276 | 四阶场响应的另一族极点与全部偶数阶的首项 | Derivation in manuscript / 已收入推导 | [thm:spin-even](paper/sections/spin_even.tex#L10) [eq:spin-split](paper/sections/spin_even.tex#L188) [eq:spin-short](paper/sections/spin_even.tex#L276) [eq:spin-long](paper/sections/spin_even.tex#L307) [eq:spin-even](paper/sections/spin_even.tex#L33) [app:spin-even](paper/appendices/spin.tex#L78) Unequal prefix lengths for orders congruent to two modulo four and the first pole for all even orders at least four. / 模四余二时的不等前缀及全部不小于四的偶数阶单位根的首次极点。 |
| 277 | 每个场次数的最短跃迁及逐边分配 | Derivation in manuscript / 已收入推导 | [thm:resonance-profile](paper/sections/resonance_profile.tex#L46) [eq:resonance-groups](paper/sections/resonance_profile.tex#L124) [eq:resonance-convert](paper/sections/resonance_profile.tex#L60) [app:resonance](paper/appendices/resonance.tex#L1) Separate field sites, bond multiplicities and conversion of the first vector pole. / 各场位置、逐键重数与向量首次极点的换算。 |
| 278 | 用只出现一次的键拆分共振跃迁 | Derivation in manuscript / 已收入推导 | [thm:resonance-factor](paper/sections/resonance_factor.tex#L3) [lem:resonance-ratio](paper/sections/resonance_factor.tex#L43) [lem:resonance-attach](paper/sections/resonance_factor.tex#L142) [eq:resonance-chain](paper/sections/resonance_factor.tex#L125) Factorization at singly used cuts with cumulative eigenvalue ratios and tuned two-state projections. / 单次切口分解、累计特征值比及调节后的两态投影。 |
| 279 | 不等端点上的自旋矩阵元与任意场次数的振幅 | Derivation in manuscript / 已收入推导 | [thm:resonance-segment](paper/sections/resonance_segment.tex#L21) [eq:resonance-integral](paper/sections/resonance_segment.tex#L93) [cor:resonance-positive](paper/sections/resonance_factor.tex#L258) [app:resonance](paper/appendices/resonance.tex#L1) Unequal endpoint spin element, signed nonvanishing for all allowed counts, recurrence and finite-field tests. / 不等端点的自旋矩阵元、全部容许次数的非零性、递推及有限域核验。 |
| 280 | 任意阶磁响应的首次极点和最高次权重 | Derivation in manuscript / 已收入推导 | [thm:resonance-response](paper/sections/resonance_response.tex#L29) [eq:resonance-response](paper/sections/resonance_response.tex#L36) [app:response](paper/appendices/resonance.tex#L83) First pole, maximal coefficient at every field order and reconstruction through ten field derivatives. / 任意场阶的首个极点、最高阶系数和十阶场导数以内的重建。 |
| 281 | 最高次项因奇偶消失后的下一项 | Superseded with explanation / 已修订 | [thm:resonance-gap](paper/sections/resonance_gap.tex#L23) [lem:resonance-vacancy](paper/sections/resonance_gap.tex#L55) [lem:resonance-hole-weight](paper/sections/resonance_gap.tex#L158) [eq:resonance-zero-cost](paper/sections/resonance_gap.tex#L320) [eq:resonance-threshold](paper/sections/resonance_gap.tex#L33) [app:response-scale](paper/appendices/resonance.tex#L153) Single-vacancy coefficient and threshold, including the previously omitted zero-bond diagonal terms. / 单空位系数及阈值，补计遗漏的零键对角项。 |
| 282 | 联合全部场响应及有限多个非零场曲线 | Derivation in manuscript / 已收入推导 | [thm:response-independence](paper/sections/resonance_independence.tex#L10) [thm:response-curves](paper/sections/resonance_independence.tex#L83) [cor:response-real](paper/sections/resonance_independence.tex#L131) Joint algebraic independence of all responses and derivatives at several field substitutions with independent couplings. / 耦合独立变化时全部响应及多种场代换下各阶导数的联合代数独立性。 |
| 283 | 保留一般场变量的前两层极点 | Derivation in manuscript / 已收入推导 | [thm:polar-second](paper/sections/polar_second.tex#L60) [eq:polar-end](paper/sections/polar_second.tex#L25) [eq:polar-local](paper/sections/polar_second.tex#L40) [eq:polar-vector](paper/sections/polar_second.tex#L202) [eq:polar-time](paper/sections/polar_second.tex#L304) [app:polar](paper/appendices/polar.tex#L1) First two Laurent coefficients as particle returns with a local insertion and both end-vacancy terms. / 用粒子回返、局部插入与两端空位项给出前两层 Laurent 系数。 |
| 284 | 一般外场方向系数的反演和重建 | Derivation in manuscript / 已收入推导 | [prop:polar-inverse](paper/sections/polar_rebuild.tex#L32) [eq:polar-reversal](paper/sections/polar_rebuild.tex#L105) [eq:polar-gap](paper/sections/polar_rebuild.tex#L139) [thm:polar-input](paper/sections/polar_rebuild.tex#L170) [prop:polar-ratio](paper/sections/polar_rebuild.tex#L228) [app:polar](paper/appendices/polar.tex#L1) Vacuum-branch inversion, sufficient data per field power, asymptotic count, conditional low-temperature bounds and rectangle reconstruction. / 真空支反演、逐场次充分输入、渐近计数、低温条件界及矩形重建。 |
| 285 | 用低温最高面积带补入重建所需的部分数据 | Derivation in manuscript / 已收入推导 | [thm:polar-area](paper/sections/polar_area.tex#L21) [eq:polar-area](paper/sections/polar_area.tex#L25) [app:polar](paper/appendices/polar.tex#L1) Finite coefficient transform, explicit area range, 38 supplied inputs through order twelve and its asymptotic limitation. / 有限系数变换、显式面积范围、十二阶内可补入的 38 项及渐近限制。 |

## 286–298　One-sided data and temperature expansions · 单侧数据与温度展开

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 286 | 低温正权积分确定了什么 | Derivation in manuscript / 已收入推导 | [lem:zero-height](paper/sections/zero_data.tex#L13) [prop:zero-ambiguity](paper/sections/zero_data.tex#L57) Ambiguity under finite field and endpoint constraints, including integer perturbations and explicit anchored examples. / 有限场数据及端点约束下的不唯一性，含整数扰动与显式端点匹配例子。 |
| 287 | 从低温零场右导数到整个正实场的 Borel 求和 | Derivation in manuscript / 已收入推导 | [thm:zero-borel](paper/sections/zero_borel.tex#L25) [eq:zero-laplace](paper/sections/zero_borel.tex#L31) [prop:zero-error](paper/sections/zero_borel.tex#L95) [eq:zero-fourier](paper/sections/zero_borel.tex#L144) Borel recovery on the right half-plane with finite derivative, input, integration and Fourier errors. / 右半平面上的 Borel 恢复及导数截断、输入、求积与 Fourier 误差。 |
| 288 | 用零场平面图计算任意单侧响应 | Derivation in manuscript / 已收入推导 | [eq:zero-box-ratio](paper/sections/zero_box.tex#L9) [thm:zero-box](paper/sections/zero_box.tex#L18) [eq:zero-box-disk](paper/sections/zero_box.tex#L21) [eq:zero-box](paper/sections/zero_box.tex#L27) Planar zero-field moment evaluation and the adjacent plus-box comparison at deep low temperature. / 零场平面图矩计算与深低温相邻全正边界盒的比较。 |
| 289 | 一处温度的零场右导数能否确定一般实场方程 | Derivation in manuscript / 已收入推导 | [lem:zero-height](paper/sections/zero_data.tex#L13) [eq:zero-point](paper/sections/zero_single.tex#L8) [thm:zero-single](paper/sections/zero_single.tex#L18) [eq:zero-integer](paper/sections/zero_single.tex#L60) [app:zero](paper/appendices/zero.tex#L1) One fixed auxiliary coupling, finite precision per order, integer recovery and a separate decoding-only test. / 一个固定辅助耦合、逐阶有限精度、整数恢复与单列的解码测试。 |
| 290 | 用前 N² 个零场响应恢复前 N 个强场整系数多项式 | Derivation in manuscript / 已收入推导 | [lem:zero-area](paper/sections/zero_moments.tex#L9) [thm:zero-moments](paper/sections/zero_moments.tex#L47) [eq:zero-moment-tail](paper/sections/zero_moments.tex#L105) [app:zero](paper/appendices/zero.tex#L1) Order-dependent coupling and a quadratic number of one-sided data, with plus-box and plane bounds. / 随目标阶数选取耦合，使用平方个单侧数据，含全正边界盒及无限平面误差界。 |
| 291 | 一个高阶零场响应携带的整系数信息 | Superseded with explanation / 已修订 | [eq:zero-one-parameters](paper/sections/zero_one.tex#L7) [thm:zero-one](paper/sections/zero_one.tex#L23) [eq:zero-one-plane](paper/sections/zero_one.tex#L55) [eq:zero-one-size](paper/sections/zero_one.tex#L65) [app:zero](paper/appendices/zero.tex#L1) One high derivative at an order-dependent coupling. Corrected the ceiling estimate without changing the required precision. / 随目标阶数选取耦合的单个高阶导数。修正向上取整估计，精度要求不变。 |
| 292 | 角矩阵在低温与强场联合展开中的全部首项 | Derivation in manuscript / 已收入推导 | [eq:wall-cost](paper/sections/wall_corner.tex#L8) [thm:wall-corner](paper/sections/wall_corner.tex#L21) [eq:wall-leading](paper/sections/wall_corner.tex#L27) [eq:wall-slack](paper/sections/wall_corner.tex#L101) [app:corner-ends](paper/appendices/reproducibility.tex#L107) Joint low-temperature and field order, equality in the weighted cut and the complete fixed-size leading exterior matrices. / 低温及场联合次数、加权切口的等号与全部固定边长外幂首项。 |
| 293 | 从高温端与强场端共用的角矩阵次数 | Derivation in manuscript / 已收入推导 | [thm:bond-corner](paper/sections/bond_corner.tex#L10) [eq:bond-leading](paper/sections/bond_corner.tex#L14) [eq:bond-raw](paper/sections/bond_corner.tex#L29) [app:corner-ends](paper/appendices/reproducibility.tex#L107) Rank-one edge expansion, two-variable divisibility, high-temperature leading eigenvalues and raw Smith orders. / 秩一边展开、双变量整除、高温本征值首项与原始矩阵的 Smith 次数。 |
| 294 | 复温度圆盘与包括零场端点的低温余项 | Derivation in manuscript / 已收入推导 | [thm:wall-disk](paper/sections/wall_analytic.tex#L15) [eq:wall-disk](paper/sections/wall_analytic.tex#L19) [eq:wall-small](paper/sections/wall_analytic.tex#L125) [eq:wall-bias](paper/sections/wall_analytic.tex#L156) [eq:wall-tail](paper/sections/wall_analytic.tex#L33) [app:wall-analytic](paper/appendices/contours.tex#L134) Complex temperature disk, opposite-boundary comparison and uniform real-field tails for all derivative orders. / 复温度圆盘、相反边界比较与全阶实场导数的一致余项。 |
| 295 | 任意片数的方格锥面在整个高温区的无零带 | Derivation in manuscript / 已收入推导 | [thm:cone-gap](paper/sections/cone_gap.tex#L12) [eq:cone-radial](paper/sections/cone_gap.tex#L77) [eq:cone-width](paper/sections/cone_gap.tex#L167) Free zero-field decay and a complex strip for arbitrary real backgrounds on cyclic covers with a single branch face. / 单分支面循环覆盖上的自由零场衰减和任意实背景复场无零带。 |
| 296 | 包括零场端点的高温角谱、行谱与压强 | Derivation in manuscript / 已收入推导 | [prop:cone-fast](paper/sections/cone_gap.tex#L191) [thm:cone-spectrum](paper/sections/cone_spectrum.tex#L29) [eq:cone-traces](paper/sections/cone_spectrum.tex#L103) [cor:cone-eval](paper/sections/cone_spectrum.tex#L150) [app:cone](paper/appendices/cone.tex#L1) Explicit substitution, all-field high-temperature spectral tails, bulk limits and evaluation from field coefficients. / 显式代换、高温全实场谱尾和体极限及由场系数求值。 |
| 297 | 在两个温度端点直接压缩有场压强的系数 | Derivation in manuscript / 已收入推导 | [thm:thermal-sweep](paper/sections/thermal_sweep.tex#L30) [eq:thermal-ranks](paper/sections/thermal_sweep.tex#L36) [eq:thermal-scalar](paper/sections/thermal_sweep.tex#L118) [eq:thermal-rect](paper/sections/thermal_sweep.tex#L139) [sec:thermal-test](paper/sections/thermal_sweep.tex#L187) Row compression at both temperature endpoints, three rectangles and two finite coefficient comparisons. / 两个温度端点的行压缩、三个矩形及两组有限阶系数核验。 |
| 298 | 同一张量维数上限下的两端插值与真实角谱 | Derivation in manuscript / 已收入推导 | [thm:paired-thermal](paper/sections/paired_thermal.tex#L14) [eq:paired-factor](paper/sections/paired_thermal.tex#L4) [eq:paired-width](paper/sections/paired_thermal.tex#L20) [eq:paired-spectrum](paper/sections/paired_thermal.tex#L29) [app:temperature-paired](paper/appendices/temperatures.tex#L243) Unequal orders, physical cut spectra and six pairs of certified widths. / 两端不等阶、物理切割谱和六组区间宽度证书。 |

## 299–299　The stepped boundary · 台阶边界

| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |
| --- | --- | --- | --- |
| 299 | 一个固定的线性方程与逐阶封闭的磁化、压强 | Derivation in manuscript / 已收入推导 | [thm:step](paper/sections/boundary.tex#L14) [eq:mcoef](paper/sections/boundary.tex#L96) [lem:split](paper/sections/boundary.tex#L131) [cor:activity](paper/sections/boundary.tex#L151) [app:activity](paper/appendices/reproducibility.tex#L1) Existence, coefficient selection, termination, split rule and pressure tails. / 存在性、逐阶选解、有限停止、间隙分解和压强余项。 |
