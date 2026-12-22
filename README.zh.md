# 《Holomorphic expanding maps》形式化说明

本版保留原来的 `Expanding`、`Classification` 和 `TheoremA` 所表达的数学条件与结论。最强的结果位于 [HolomorphicExpanding.lean](HolomorphicExpanding.lean)。

```lean
theorem theoremA_of_realization (d : ℕ) (r : AffineRealization d) : TheoremA d
```

**Theorem A 仍有一个显式前提。** 下表区分已经验证的结论和需要继续证明的部分。

| 研究问题 | Lean 中的结果 |
| --- | --- |
| 实扩张映射的基本群有什么限制？ | `Expanding.fundamentalGroup` 从扩张条件直接推出基本群无挠且虚幂零，不用全纯性或仿射实现。 |
| 给定基本群作用和诱导单射，能否构造相应的幂零李群与仿射实现？ | `AffineRealization d` 是仍需证明的命题，详细要求见下文。 |
| 给定仿射实现，还要假设拓扑共轭或模型的扩张性吗？ | 不需要。`AffineData.conjugacy` 构造等变共轭，`AffineData.contracts` 证明线性部分的负迭代在紧集上一致趋于单位元。仿射提升允许带有平移项。 |
| 给定实拓扑分类，能否完成全纯分类？ | 可以。`classification_of_model` 和 `theoremA` 已完成这一步。局部平均、导数估计和逆函数定理给出本文所需的轨道光滑性，不依赖一般形式的 Bochner–Montgomery 定理。 |

## 剩余工作

[ExpandingGroup.lean](HolomorphicExpanding/ExpandingGroup.lean) 中的 `LiftGeometry.deckFacts` 已经给出有限生成、无挠、虚幂零、诱导单射像的有限指数，以及一个在所有自同态下都不变的有限指数幂零正规子群。

下一步要用这些结论构造 [AffineData](HolomorphicExpanding/AffineData.lean)。设覆盖变换群为 Γ，提升诱导的单射为 φ。需要在一个实维数为 2d 的单连通幂零李群 G 上实现 Γ 的余紧、真不连续仿射作用，要求线性部分只有有限多个，并找到满足下式的仿射同胚 T。

$$
T(x)=tA(x),\qquad T(\gamma\cdot x)=\varphi(\gamma)\cdot T(x).
$$

这里 A 是拓扑群自同构。还需验证若 x 的所有非负整数次幂均落在同一个紧集内，则 x 是单位元。[MalcevPowers.lean](HolomorphicExpanding/MalcevPowers.lean) 已证明对数坐标或忠实连续幺幂表示可推出这一性质。

可对照 [Dekimpe 的综述](https://arxiv.org/abs/1603.07654) 的推论 4.3、定理 5.1 和引理 5.2。这些是群的实现及同态延拓所对应的经典结果。把所得李群的维数与原流形的实维数对应起来，也需要在 Lean 中落实。

## 复核

本版用 Lean 4.36.0。在解压后包含 `lakefile.toml` 的目录中运行以下命令。首次运行需要联网获取依赖。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[验证记录](verification.txt) 同时给出了命题类型和公理检查结果。公理检查能发现证明占位符或额外公理。判断是否还有外部数学假设，应直接查看 `theoremA_of_realization` 的类型和 `AffineData` 的字段。

代码来源、版本及许可见 [英文说明](README.md)。原论文中的方法说明对应旧版公开仓库。本版将 Lean 工具链升级为 4.36.0，并将数学假设缩减为仿射实现。
