# U265 形式化命题与期刊原文核对

**私密 · 2026 年 12 月 16 日（UTC）· AI 独立审读**

**结论。** `U265.dhl_conjecture12` 覆盖期刊猜想 12 的完整陈述。`U265.conjecture12` 允许任意底类型，`U265.hall_transfer` 对应冻结稿式 (4)，`U265.optimal` 排除了常数项固定为 1 时更小的一次项系数。未发现额外的组合假设、结论弱化、空边界遗漏或非标准公理依赖。

## 一、定义和类型逐项比对

已对照 Duffus、Howard、Leader，*The width of downsets*，[期刊第 56 页第 6 节猜想 12](https://www.math.emory.edu/~dwight/papers/20-DHL-Downsets-EJC.pdf#page=11)及 [arXiv 1710.05714v2 第 16 页](https://arxiv.org/pdf/1710.05714#page=16)的排版原页。记 $C=\binom{2r-1}{r}$，$P=2^{2r-2}-1$。目标是 $|\downarrow T|\le (P/C+1)t+1$。

| 核对项 | Lean 实际含义与判断 |
|---|---|
| 底集与生成族 | `Conclusion.lean` 的 `dhl_conjecture12` 对任意自然数 $n,r,t$，要求 $r>0$、$T$ 是 `Finset (Finset (Fin n))`、基数为 $t$、每个成员大小为 $r$。内外两层均去重。没有固定 $n$ 或要求 $n=2r-1$。 |
| 生成下闭族 | `Basic.lean` 的 `down` 为所有生成集的幂集之并。`mem_down` 等价于存在 $y\in T$ 使 $x\subseteq y$。`level_top` 从等势包含推出顶层恰为 $T$。 |
| 反链量词 | `Heavy` 遍历下闭族的所有有限子族 $A$，不限定层数。下闭族有限，故已穷尽所有子族。展开 mathlib 的 `IsAntichain` 与 `Set.Pairwise`，恰为 $x,y\in A$ 且 $x\subseteq y$ 则 $x=y$。要求 $A$ 的基数至多为 $t$，顶层本身达到该值。 |
| 一般底类型 | `conjecture12` 使用 `[DecidableEq α]` 构造有限并，无 `Fintype`、`Nonempty` 或其他底集约束。独立探针在任意类型上以成员关系指定下闭族，证明内部采用经典逻辑即可消除外部的可判等参数。 |
| 数值解释 | `conjecture12_nat` 证明 $C\,\lvert\downarrow T\rvert\le C+(P+C)t$。`clear_denominator` 用 $r\le2r-1$ 证明 $C>0$，并以 $2^{2r-2}\ge1$ 保证自然数减一无截断。期刊版本的除法在实数中进行，分子末尾减一在幂外，最末加一在乘积外。 |
| 锐性 | `Sharp.lean` 在 $b$ 个互不相交的 $2r-1$ 元底集上取完整第 $r$ 层。标签给出不交性，逐块用 Sperner 定理控制反链，计数仅计一次空集。`sharp_real` 对每个 $r,b\ge1$ 给出 $t=bC$ 的等号族。`optimal` 对每个实数 $c<1+P/C$ 给出满足 $c\,t+1<\lvert\downarrow T\rvert$、规模为 $bC$ 的合格集合族。其底类型为两个有限类型的积，满足原题允许底集大小变化的要求。未断言所有 $t$ 取等或完成等号分类。 |

## 二、局部引理与边界

独立通读了 `U265.Conclusion` 及其十个项目内依赖模块。证明中涉及的额外前提均在应用时导出。

- `Basic`、`Hall` 将邻域定义为下一层中含某个给定成员的集合。用混合反链推出顶层任意子族的扩张，下层可延伸性从生成集内增添元素得到。
- `Sibling`、`Incidence` 用并集和交集分别恢复两个原像。限制到 $Q=N_k(E)$ 后，每个 $X\in E$ 的完整上邻域仍在 $Q$ 中。上方计数保留整个第 $k+2$ 层。
- `Scalar`、`Weighted`、`Transfer` 处理平方余项、零权重和带符号的左侧权重。右侧上界非负，所以允许直接使用截断前的左侧值。`hall_transfer` 对任意下闭有限族、自然数 $k$、实数 $a>0$，由第 $k$ 层可延伸及第 $k+1$ 层所有子族的 $a$ 倍扩张，推出每个 $E\subseteq K_k$ 满足 $(1+(k+2)a)|E|\le(k+1)|N_k(E)|$。`hall_transfer_local` 只要求 $E$ 中的面可延伸。
- `Expansion`、`Sum`、`Conclusion` 保留所有 $i<r$、所有子族的量词。此时 $2r-1-i\ge r>0$。归一化后只对正层求和，零层基数单独用至多 1 控制。`Sharp` 的构造只用于取等和排除较小系数。

允许 $k=0$、$E=\varnothing$、$t=0$ 和 $n=0$。空生成族的下闭族为空。$r=1$ 时总量界化为 $t+1$，不需要下降步骤。$r=0$ 不在期刊公式的正秩范围内，另由 `zero_rank` 证明总量至多为 1。

## 三、独立检查与复现

在 Lean 4.24.0 下读取编译后主定理的实际类型及相关定义体，并对上述 11 个模块的 60 个公开定义和定理逐项运行 `#print axioms`。50 项依赖 `propext`、`Classical.choice`、`Quot.sound`，9 项仅依赖前述第一和第三项，1 项无公理依赖。源码未发现占位证明、项目自设公理、原生计算跳过内核检查或不安全声明。`Classical.axiomOfChoice` 用于选取度数极小的面，其依赖已包含在上述标准公理中。

附带的 `verify/Statement.lean` 有七项可复查的 Lean 证明。前五项在命题中避开项目自定义概念，分别核对期刊表述、一般底类型、反链双向等价、锐性和直接从下闭族筛选邻域的转移引理。后两项专查空族和秩一。工程构建后，在工程根目录运行以下命令。

```bash
lake env lean -DwarningAsError=true verify/Statement.lean
```

本次运行退出码为 0，无警告，七项均仅依赖上述三条标准公理。探针调用已导出的定理，检查其能否推出独立书写的目标。该步骤不承担全依赖清洁重建、内核重放、人类同行评审或优先权调查。

审读版本可用以下命令定位。只列入当时构成 `U265.Conclusion` 依赖闭包的项目源码，排除后续新增模块。

```bash
sha256sum U265/{Basic,Conclusion,Expansion,Hall,Incidence,Scalar,Sharp,Sibling,Sum,Transfer,Weighted}.lean | sha256sum
```

所得摘要为 `b5a36350a3bb38c00e1b4e266ac6caf9978e51ae6c4dcd39c4c058d99274c99f`。
