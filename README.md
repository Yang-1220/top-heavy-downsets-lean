# A local Hall transfer and the sharp size of top-heavy downsets

**Yang Chen** (sole human author)

**alphaXiv:** [2612.hall-transfer-top-heavy-downsets](https://www.alphaxiv.org/abs/2612.hall-transfer-top-heavy-downsets)


**结论**　已证明 Duffus、Howard、Leader 在 *The width of downsets*（2019）第 6 节提出的猜想 12，并形式化逐层任意子族的加强界和最优常数的达到性。此包保留原始冻结材料的校验信息，原件单独保存。

**入口**　英文论文 [Top-Heavy-Downsets.pdf](paper/Top-Heavy-Downsets.pdf)，附 [LaTeX 源文件](paper/U265-Hall-Transfer.tex)。[数学审查](Audit-Math.md) 提供另一种余量推导，[命题审查](Audit-Statement.md) 核对定义、量词、端点和常数。

## 证明了什么

设 $r\ge1$，$T$ 是 $t$ 个互异 $r$ 元集组成的有限族，$K=\downarrow T$。仅假设 $K$ 中所有反链的基数都不超过 $t$。令 $K_i$ 为第 $i$ 层，$N_i$ 为在 $K_{i+1}$ 内的上邻域。对所有 $0\le i<r$ 和所有 $S\subseteq K_i$，

$$
|N_i(S)|\ge\frac{2r-1-i}{i+1}|S|,\qquad
|K|\le \left(1+\frac{2^{2r-2}-1}{\binom{2r-1}{r}}\right)t+1 .
$$

第二式是[期刊第 56 页猜想 12](https://www.math.emory.edu/~dwight/papers/20-DHL-Downsets-EJC.pdf#page=11)，另见 [arXiv v2 第 16 页](https://arxiv.org/pdf/1710.05714#page=16)。$t=0$ 时允许 $K$ 为空。用 $b$ 个两两不交的完整块对每个正整数 $b$ 取得总量等号。单块在各个下层取满层时也让第一式取等。本工程未分类所有等号族。

## 在哪里看 Lean 证明

全部定理均在 U265 命名空间。工程总入口为 [U265.lean](U265.lean)，独立的语义检查另放在 [verify/Statement.lean](verify/Statement.lean)。

| 原稿步骤 | 模块 | 关键定理 |
|---|---|---|
| 对象、生成族和顶层 | Basic | mem_down、level_top、closed_down |
| 混合反链及可延伸性 | Hall | hall_base、deg_pos |
| 式 (3) 的带符号版本 | Weighted | weighted |
| 式 (5) 和 (7) 的两次单射 | Sibling | deg_sibling、below_card、sibling_sum |
| 式 (8) 与精确平方余项 | Scalar | square_identity、scalar_bound、edge_bound |
| 限制到上邻域后两次数边 | Incidence | filter_restrict、charge_sum、upper_sum |
| 核心式 (4) | Transfer | transfer_weights、transfer_cancel、hall_transfer_local、hall_transfer |
| 任意子族的式 (1) 与整层 | Expansion | descent_step、expansion、neighborhood_bound、normalized |
| 正层二项式求和与式 (2) | Sum、Expansion | binom_sum、sum_bound、conjecture12_nat |
| 原题的实数形式 | Conclusion | conjecture12、dhl_conjecture12 |
| 多块构造与实数最优性 | Sharp、Conclusion | Blocks.heavy、Blocks.attains、sharp、sharp_real、optimal |
| 各层邻域常数同时可达 | LocalSharp | full_neighborhood、neighborhood_sharp |

其中 dhl_conjecture12 直接用 Fin n、生成集的幂集并和反链写出期刊原题。主证明使用的带符号计数通过删除最小权顶点作有限归纳。它允许左侧直接使用截断前的值，上界仍为非负。归纳的是任意有限集合的大小，没有预设规模上限。

## 复现

在解压后的 U265 工程目录中使用 Linux x86-64、Bash、Python 3.10 以上、curl 7.66 以上、GNU tar、zstd 和 sha256sum。测试系统为 Debian 13。建议预留 5 GB 临时空间。默认脚本读取本包锁定的公开依赖，首次运行需要能访问相应的公开下载地址。私有研究文件留在本地。

先验证包内全部文件，再按本文验收中最严格的方式从源码重编 Lean 外部包和项目。

~~~bash
sha256sum -c SHA256SUMS.txt
U265_FROM_SOURCE=1 bash rebuild.sh
~~~

如希望用已锁定的官方 mathlib 缓存重编项目，运行以下命令。

~~~bash
bash rebuild.sh
~~~

两条命令各自创建全新工作目录，不覆盖包中任何证明或历史日志。目录位置打印在终端。复编脚本自动解包官方 Lean 4.24.0 Linux 工具链，验证依赖，在新目录中运行 Lake、独立命题检查、公理核对和内核重放。Lean 编译器和自带标准库采用官方发行版。源码模式重新编译所有用到的 Lean 外部包模块，包括 mathlib 及其依赖，使用发行版的 ProofWidgets 网页资源。缓存模式以已校验的 997 个上游缓存文件替代外部包编译步骤。两种模式均不带入项目编译产物。脚本默认不删除复编目录，以便检查。

为再次离线运行，可把环境变量 U265_INPUTS 设为前次成功复编工作目录内 .inputs 的绝对路径。源码模式只要求表中锁定的 12 个归档。缓存模式另需其 cache 子目录中的 997 份归档。为保持交付精简，本包不嵌入这些第三方二进制文件。无需先运行 lake update。本包的 Lake 配置使用本地路径，各路径由脚本从固定归档填充。直接在尚未准备依赖的原包根目录运行 lake build 将找不到 mathlib。

| 文件 | 用途 |
|---|---|
| lean-toolchain、lakefile.toml、lake-manifest.json | 固定 Lean 版本和项目依赖路径 |
| verify/sources.lock.json | Lean 发行包、mathlib 与 8 项传递包、ProofWidgets JS、leantar 的 URL 与 SHA-256，源码包另含 Git 提交 |
| verify/mathlib-cache.lock.tsv | 每个官方缓存对象的模块名、文件名与 SHA-256 |
| verify/Axioms.lean、verify/Statements.lean | 逐项输出公理依赖及声明类型 |
| verify/Statement.lean | 7 项独立重述，逐元素反链条件、原题、一般底类型、锐性、直接邻域、空族与秩一 |
| verify/Replay.lean | 从对象文件读取数据，向未预载 U265 的 Lean 内核重放所有项目声明 |
| verify/check.sh、verify/audit.py | 检查公开声明数、异常公理、重放成功状态及源码禁用项 |

## 验收记录

- [从外部包源码完整重建](logs/source-build/clean-build.log) 编译 997 个外部模块和 13 个项目模块。另有 [全新缓存重建](logs/fresh-cache/clean-build.log) 与 [已校验归档离线重建](logs/offline/clean-build.log)。三次均在同一宿主机的隔离目录完成。
- [声明类型](logs/source-build/statements.log)、[公开公理清单](logs/source-build/axioms.log)、[独立改写](logs/source-build/statement-probes.log) 和 [内核重放](logs/source-build/kernel-replay.log) 的输出分别逐字节相同，见 [对比记录](logs/comparison.log)。13 个模块含 10 个公开定义和 53 个公开定理。113 是包含私有声明和自动生成项的内核计数。
- [原始输入复核](logs/original-checks.log) 对应 provenance 目录中的三个原始清单副本。lean-sources.sha256 另列本次交付的 13 个源文件和三个工程配置的散列。根目录 SHA256SUMS.txt 覆盖自身以外的所有交付文件。
- qa 目录只复算数学审查附录中有限算例的有理数等式，执行 python3 qa/check_residuals.py 可重现。它独立于 Lean 项目、清洁构建和验收判据。
- 数学审查中式号指原始冻结稿。本次论文采用等价的带符号邻域计数，并标注了形式化入口。独立命题审阅锁定的 11 个核心模块后来增补了 LocalSharp 和总入口，两者均在三套完整构建、清单和内核重放内。

本项目由 Yang Chen 发起和协调。数学推导、形式化、论文写作与内部审查由 AI 完成。未独立实现另一套证明内核，未作人类同行评审、全球首创性或时间戳链上确认的认定。Published on alphaXiv: [2612.hall-transfer-top-heavy-downsets](https://www.alphaxiv.org/abs/2612.hall-transfer-top-heavy-downsets).
