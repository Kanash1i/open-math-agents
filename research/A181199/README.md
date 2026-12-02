# A181199 的 Lean 形式化证明

把 $1,\ldots,rN$ 填入 $r\times N$ 的矩形，要求每一行、每一列以及两个向下的对角方向均严格递增。官方序列 $a(N)$ 取 $r=5$。Christoph Koutschan 在 2023 年提出了这个计数的三阶、24 次多项式递推。minimumnz 公布了通过有序列、Volterra 核和交替路径证明递推的书面论证及符号证书。本目录给出了官方原题、三行条件 H1 和混合高度条件 H2 的完整 Lean 证明。[OEIS](https://oeis.org/A181199) · [Kauers 与 Koutschan，§6.4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.html) · [minimumnz 的书面证明与证书](https://github.com/minimumnz/open-math-agents/tree/8299a4ce2eceff23d134fffb9f5b73c3cd73bf38/research/five-row-tableaux) · [Left to Solve 归约 #127996](https://github.com/lefttosolve2/open-math-agents/pull/127996)

## 最终定理

| 结论 | 已核验的 Lean 定理 |
|---|---|
| 五行填表的三阶整系数递推，对所有正宽度成立 | [A181199.Proof.recurrence](A181199Proof.lean) |
| 使用四个相邻宽度的直接证明 | [A181199.Proof.recurrence_four_widths](A181199Direct.lean) |
| 已合并归约的三行 H1、混合高度 H2 | [A181199.Proof.three_rows 和 mixed_heights](A181199Proof.lean) |

[最终审计](FinalAudit.lean) 把第一条放入官方命题的精确类型，又将混合公式放入已合并归约的 H2 类型。四项定理的传递依赖都只含 Lean 的三个标准公理。[内核输出](final-axioms.txt)

## 从整数填表到积分

设 $a_{r,N}$ 为相应的整数填表数，$C_r=\{0\leq x_1<\cdots<x_r\leq 1\}$，取核 $K_n(u,v)=\mathbf 1_{u<v}(v-u)^n/n!$。对任意自然数 $r,n$，`A181199.Fold.endpoint_formula` 无条件证明

$$
\frac{a_{r,n+2}}{(r(n+2))!}
 = \int_{C_r}\int_{C_r}\det\bigl[K_n(x_i,y_j)\bigr]_{i,j=1}^r\,dx\,dy .
$$

- `Interlacing.lean` 把两个递增列交错的指示函数写成阶梯矩阵的行列式，并接到题面的计数定义。
- `OrderVolume.lean` 证明每一个坐标排列在 $d$ 维单位立方体内占据 $1/d!$ 的体积，坐标相等的边界为零测集。对满足偏序条件的排列求和，得到整数填表数与连续模型的关系。
- `Volterra.lean` 证明阶梯核与正部除幂核的标量卷积公式。`Andreief.lean` 证明乘积测度上的 Andréief 恒等式及有序立方体版本。`ColumnIntegrals.lean` 与 `Fold.lean` 逐列积掉内部坐标，将 $r(n+2)$ 维积分降到 $2r$ 维。`official_endpoint_formula` 左侧直接使用站内定义 `OMA.S_oeis_a181199.a`。

## 端点、路径和环

- `EndpointSigns.lean` 在三行和五行时把端点排列的符号写成显式匹配和。`SignedChambers.lean`、`SignedFormula.lean` 消去两端列的排序限制。五行版本在 `MatchingExpansion.lean` 中进一步写为有向比较边与核的有限求和。
- `Pinning.lean` 的 `pin_peak` 和 `pin_valley` 对相邻因子作分部积分，把转折点固定在 1 或 0。`WeightedPath.lean`、`IntegralRaising.lean` 和 `BoundaryProduct.lean` 等文件将局部公式接成任意长度的真实路径积分升指数公式，并证明边界项等于左右两段积分之积。代数部分和完整文件索引见[证书说明](certificate-notes.md)。
- `CycleFaces.lean` 从立方体按最大坐标分区出发，证明有向 Volterra 多重图的齐次积分可以在所有汇点处切开。每个偶长交替环的积分乘以“边数加总次数”后，等于在每个汇点固定高度 1 所得积分之和。
- `FreeEndpoints.lean` 积去单条边的自由端点，并给出任意两个指数的平行二边环精确值。`ShortCycles.lean` 通过反射和换序，将四边环的两个切口都识别为原证书使用的、两端固定在 0 的四步路径积分。

## 匹配展开的有限分类

三行展开有 $4^2=16$ 项，五行展开有 $26^2=676$ 项。每一项含真实的有向核。一个分类证书记录各连通分量的类型、是否反射以及它占用的变量编号。

- `Networks.lean`、`Contractions.lean` 与 `NetworkReduction.lean` 建立有向边的实数积分语义，并证明逐点消去自由端点及可卷积的两条边保持积分。`ComponentMeasure.lean`、`NetworkComponents.lean` 和 `Classification.lean` 证明分量积分可乘、孤立坐标可省略、顶点可用任意单射重标。
- `CycleTraversal.lean` 按原证书的遍历顺序处理二边和四边环。四边环产生两条四步路径，其指数列表相差两位循环平移。`ClassificationShapes.lean` 列出最后用到的 6 个三行类别和 33 个五行类别，以及每类的带符号整系数。
- `ClassificationTableCore.lean` 从每一项的原始匹配边重新计算化简结果，对照经反射、重标后的标准图，检查整张有向图的边及其重数、次数和端点。两套表的 `all_valid` 核验全部图数据，`weights_correct` 核验汇总系数，`sum_classes` 给出任意核次数下的积分恒等式。可用 `python3 make_class_table.py /path/to/five-row-tableaux-certificate.py --output /tmp/table-check` 重新生成四份表文件。

## 从分类到精确递推

对每个 $N=n+j\ge 2$，[five_count_scaledTable](ClassifiedHeights.lean) 用同一参考宽度 $n$ 把真实的五行计数写成 33 类规范积分的带系数和。三行公式有 6 类。[IntegralDAG.lean](IntegralDAG.lean) 证明 314 个路径的真实积分满足证书递推；[CertifiedPathOracle.lean](CertifiedPathOracle.lean) 证明这些数值与有理函数坐标吻合。剩下的两个基础积分分别来自长度为 3、5 的路径；在三行、一阶混合高度以及最终的五行三阶递推中，相关坐标通过已检查的多项式恒等式消去。

## 有限宽度与四宽度坐标

- `PrefixSteps.lean`、`PrefixCount.lean`、`PrefixWords.lean` 与 `GridStep.lean` 给出从题面定义计算的前缀动态规划。`WidthTable.lean` 在 Lean 内核中检验宽度 1 至 9 的所有数值。`InitialResidual.lean` 据此证明原三阶递推对起始指标 1 至 6 成立。
- `PolyArithmetic.lean`、`CoordinateCertificate.lean` 与 `CertificateBridge.lean` 从整数系数表核验原递推、三行公式和混合高度公式所需的多项式恒等式。`recurrence_of_large_coordinates` 已将原题归约为对每个 $n\geq 7$ 成立的 `countCoordinates n`，即四个连续宽度的真实填表数须由同一对基础路径积分按指定系数组合而成。该前提由 [FourWidths.lean](FourWidths.lean) 与 [CertifiedMatches.lean](CertifiedMatches.lean) 对全部 $n\geq7$ 证明。

## 复验

使用 Lean 4.33.1 和 mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。在已安装对应依赖的 Lake 项目环境中运行下列命令，Python 需要 3.9 或更新版本。

```sh
python3 verify.py --target FinalAudit /path/to/lake-project
```

脚本在临时目录按 import 顺序重新编译所有 Lean 模块，再对每个公开定理运行 `#print axioms`。随附的官方题面包含未填的猜想，因而在单独编译题面时 Lean 会提示 `declaration uses sorry`。脚本逐条检查本目录所证定理的公理依赖，并在出现 `sorryAx` 或任何超出 `propext`、`Classical.choice`、`Quot.sound` 的公理时报错。

[证书节点表](PathDAG.lean) 有 314 个不同的路径，正次数的积分类别来自有向图分解和路径升指数公式。每一个有理函数化简都经 Lean 的精确整数运算核验。站内单文件默认限额为 512 KiB，当前版本提供分模块源码和可在空目录中重新检查的归档。用下列命令可在相同源码上生成逐字节一致的归档。

```sh
python3 bundle.py FinalAudit ../A181199-Lean.tar.gz
```
