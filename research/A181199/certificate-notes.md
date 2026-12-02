# A181199 的多项式证书和路径恒等式

原始递推由 Christoph Koutschan 提出。minimumnz 的公开证明把五行 tableau 的四个连续宽度表示为同一组三个坐标，并附有 SymPy 证书。本目录的 Lean 文件核验了整系数运算、与原始递推的连接以及路径升指数公式。[原命题](https://oeis.org/A181199) · [minimumnz 的证明](https://github.com/minimumnz/open-math-agents/blob/8299a4ce2eceff23d134fffb9f5b73c3cd73bf38/research/five-row-tableaux/proof.typ) · [原始证书](https://github.com/minimumnz/open-math-agents/blob/8299a4ce2eceff23d134fffb9f5b73c3cd73bf38/research/five-row-tableaux/five-row-tableaux-certificate.py)

| 文件 | 已核验结论 |
|---|---|
| [PolyArithmetic.lean](PolyArithmetic.lean) | 整系数表用 Horner 法求值，逐项加法和卷积乘法与普通环运算相容。 |
| [CoordinateCertificate.lean](CoordinateCertificate.lean) | 提取三行的两个宽度、五行的四个宽度，分别验证 Koutschan 四宽度关系、三行和五行混合关系、Sun 三行关系。每条关系的三个坐标均为零多项式。三个定理适用于任意交换环。 |
| [CertificateBridge.lean](CertificateBridge.lean) | 整系数表还原站内原题的四个 24 次多项式。当宽度至少为 7 时，三个共同分母恒正。如果实际计数具有指定的共同路径坐标，则该宽度的原始整数递推成立。 |
| [WeightedPath.lean](WeightedPath.lean) | 对任意长度交替路径，从真实的 Volterra 核证明端点加权式。可测路径在有限测度下取值于单位区间，且两端差固定时，积分版加权式成立。 |
| [Raising.lean](Raising.lean) | 从端点加权式和相邻两次升指数的差分式推出任一坐标的升指数公式，包含所有内部顶点。 |
| [PathSplit.lean](PathSplit.lean)、[CubeSlice.lean](CubeSlice.lean)、[IntegralRaising.lean](IntegralRaising.lean) | 用 Fubini 抽出任意内部顶点，套用局部峰、谷的分部积分公式，将其余所有边和其余坐标一并计入，所得公式直接适用于真实路径积分。 |
| [BoundaryProduct.lean](BoundaryProduct.lean) | 将边界项的剩余自由顶点分成左右两组，证明它等于左右两条更短路径的积分之积。最终定理为 `factored_path_raising`。 |
| [PathSymmetry.lean](PathSymmetry.lean)、[SegmentNormalization.lean](SegmentNormalization.lean) | 路径反序不改变积分。每个短边界路径通过重新编号和必要的单位区间反射，化为与原路径相同的规范积分。 |
| [ScaledRaising.lean](ScaledRaising.lean)、[ScaledPathLaws.lean](ScaledPathLaws.lean) | 分拆后长度相加，使阶乘归一化保持乘积。对所有合法的整数偏移列表，真实积分均满足证书所用的单边值、反序和升指数规则，最终定理为 `scaledPathLaws`。 |

`recurrence_of_coordinates` 的结论是站内原题的 Lean 类型。[InitialResidual.lean](InitialResidual.lean) 检查宽度 1 至 6。[FourWidths.lean](FourWidths.lean) 和 [CertifiedMatches.lean](CertifiedMatches.lean) 证明宽度至少为 7 时四个真实计数具有同一组三个坐标。最终结果见 [A181199Direct.lean](A181199Direct.lean)；[A181199Proof.lean](A181199Proof.lean) 同时给出已合并归约的 H1 与 H2，并经该归约推出原题。

要复现符号系数，可运行 `python3 generate_polys.py five-row-tableaux-certificate.py CoordinateCertificate.lean`。程序核对原证书的 SHA-256，使用 SymPy 生成以 $x=n-7$ 为自变量的整系数表。三个坐标分别乘以共同分母，再由 Lean 的 `decide +kernel` 验证卷积恒等式。重新生成的文件与本目录的副本逐字节相同。本次核验使用 Lean 和 Mathlib 4.33.1。

## 真实积分与混合高度

[ComponentCoordinates.lean](ComponentCoordinates.lean) 从真实路径积分出发，在任意 $n+j\ge 2$ 时，把每条边的 $n!$ 归一化因子提出。两边环对应一次沿环切开，四边环对应两次切开。五行的每个分量组合总有五条边，三行的每个组合总有三条边。结合逐项核验的匹配分类，[ClassifiedHeights.lean](ClassifiedHeights.lean) 得到所有这些宽度的真实五行计数与 33 类积分的精确等式，以及三行计数与 6 类积分的等式。

[RectangularPrefixes.lean](RectangularPrefixes.lean) 对任意矩形高度证明逐行填数等价于行长递推。[ThreeWidthTable.lean](ThreeWidthTable.lean) 据此从三行填表的定义核验宽度 1 至 7 的数值依次为 1、1、4、29、290、3532、49100。[MixedHeightIdentity.lean](MixedHeightIdentity.lean) 和 [SunHeightIdentity.lean](SunHeightIdentity.lean) 在前六个起始宽度直接核验两式，并将自宽度 7 起的路径坐标代入原版 H2 和 H1。随附归约与平台快照的文件逐字节相同，Git blob 为 `1c3af52c42c81a1afc49f39e3ae63c18e9ec4307`。[原版 Lean 归约](https://github.com/lefttosolve2/open-math-agents/blob/6c078d7cc47f184ffe28561a4ca1ae11db0b9580/reductions/oeis-a181199.R1.lean)
