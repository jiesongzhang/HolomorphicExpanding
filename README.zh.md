# 全纯膨胀映射

本项目用 Lean 4.36 形式化了Jiesong Zhang 的 *Holomorphic expanding maps* 的 **Theorem A**。紧连通复流形上的全纯膨胀映射，双全纯共轭于复 infra-nilmanifold 上的仿射膨胀自映射。

[主定理入口](HolomorphicExpanding.lean) 对任意复维数成立。仿射实现和所需的拓扑分类都已在工程内证明。

```lean
import HolomorphicExpanding
open HolomorphicExpanding

example : ∀ d : ℕ, TheoremA d := theoremA
#print axioms HolomorphicExpanding.theoremA
```

## 命题与范围

[精确定义](HolomorphicExpanding/RigidityCore.lean) 中，`Expanding` 要求存在光滑黎曼度量和统一常数 $c>1$，使切向量的长度平方至少扩大 $c$ 倍，对应原文的 $c=λ^2$。`classification` 从复图册推出同一图册的实光滑性，再使用全纯性和膨胀性得到结论。

`Classification d f` 给出商空间、全纯仿射膨胀映射、双向全纯的同胚和共轭等式。覆盖群的最终实李群图册维数为 $2d$，复结构在左平移和覆盖变换下不变。这里没有要求乘法关于两个变量联合全纯。本项目覆盖主定理，未形式化论文第 3 节的例子。

## 证明路线

1. [覆盖与增长](HolomorphicExpanding/ExpandingGroup.lean) 从膨胀条件构造逆映射收缩的万有覆盖提升。利用群增长、Gromov 定理和有限阶元素共轭类的有限性，证明基本群无挠且虚幂零。
2. [Hall 坐标](HolomorphicExpanding/HallStep.lean) 在全不变的有限指数幂零子群上，沿无穷循环商归纳构造整数坐标。用离散求和及下中心列控制乘法、求逆和共轭。
3. [Mal’cev 完备化](HolomorphicExpanding/Malcev.lean) 将整数格上的多项式恒等式延拓到实坐标空间，构造单连通幂零实李群，证明格的离散余紧性、唯一开根、幂逃逸和有限指数像自同态的延拓。
4. [仿射实现](HolomorphicExpanding/MalcevAction.lean) 通过有限商上的分裂和共轭构造完整的覆盖变换群作用，并实现原映射诱导的自同态。
5. [共轭](HolomorphicExpanding/ShubConjugacy.lean) 构造等变半共轭，证明其为同胚，移到不动点后得到归一化模型。
6. [复结构与轨道正则性](HolomorphicExpanding/OrbitRegularity.lean) 利用稠密平移和全纯极限定理得到所有左平移的全纯性，再通过局部平均和常秩定理证明轨道同胚及其逆光滑。此处只证明本题需要的正则性结论。

## 复核

在仓库根目录依次运行

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[审计脚本](Audit.lean) 核对主定理类型，检查 91 个声明的公理依赖，并确认 24 项关键结果确实出现在主定理的证明依赖中。[验证记录](verification.txt) 显示主定理只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。第三方证明来源、版本与许可见[英文说明](README.md)。
