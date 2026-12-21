# E23 in Lean 4 · 临界压强的双矩阵误差

[Manuscript · 原稿](../papers/critical-matrix/main.tex#L40) · [Main theorem · 主定理](IsingInAField/CriticalFoldingManuscriptMain.lean#L43) · [Coverage · 逐项对应](COVERAGE.md) · [Axiom audit · 公理审计](Audit.lean)

For every positive integer bond dimension $D$, the critical pressure deficit $\delta_D$ is strictly positive. With $a_D=-\log\delta_D/\log D$, the formal theorem proves the following bounds.

对每个正整数键维数 $D$，临界压强误差 $\delta_D$ 严格为正。记 $a_D=-\log\delta_D/\log D$，形式化主定理给出

$$
\frac{12}{1+2\sqrt{6}} \le \liminf_{D\to\infty} a_D
\le \limsup_{D\to\infty} a_D \le 24.
$$

The [variational definition](IsingInAField/CriticalTrialManuscriptDefinition.lean#L11) proves that the maximum over nonzero pairs of complex matrices is attained, using the Euclidean operator norm. It relates the deficit to the thermodynamic limit of the torus pressure. The [main theorem](IsingInAField/CriticalFoldingManuscriptMain.lean#L43) has no additional hypotheses.

[变分定义](IsingInAField/CriticalTrialManuscriptDefinition.lean#L11)证明了在不全为零的复矩阵对上，按最大奇异值计算的比值能取到最大值，并将误差与环面压强的热力学极限联系起来。[主定理](IsingInAField/CriticalFoldingManuscriptMain.lean#L43)没有额外假设。

## Reproduce · 复核

With Git and elan installed, run from the repository root. The [toolchain](lean-toolchain) selects Lean 4.19.0 and the [manifest](lake-manifest.json) pins mathlib and its dependencies.

安装 Git 和 elan 后，在仓库根目录执行以下命令。项目固定了 Lean 4.19.0 和各项依赖的版本。

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

[IsingInAField.lean](IsingInAField.lean) imports E23 and its prerequisites. The audit checks transitive axiom dependencies of public project theorems, checks the main statement against its expected type and reports the axioms of selected results. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

[默认入口](IsingInAField.lean)导入 E23 及其依赖。审计检查项目公开定理的传递公理依赖，核对主定理的完整类型，并列出若干关键结论所用的公理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。

This directory covers E23 only. The [finite calculations](../checks/critical-matrix/) provide separate numerical checks.

本目录的形式化范围仅限 E23。[有限系统计算](../checks/critical-matrix/)提供独立的数值核查。
