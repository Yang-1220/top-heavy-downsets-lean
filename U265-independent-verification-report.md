# U265 独立验收报告（私密，未公开）

- 验收时间：2026-12-15 23:45–23:53 PST
- 附件 SHA-256：7bf361b7555f425106cd822a75257ffb010beaefd5aaddc28263c4839e28cd04
- 命题：Duffus–Howard–Leader, The width of downsets (2019) Conjecture 12（top-heavy downsets），及逐层任意子族加强界与最优常数达到性。
- 包内 SHA256SUMS.txt 全部 OK；源码筛查无 sorry/admit/native_decide/自定义 axiom。
- 干净重编：工程 rebuild.sh（官方 mathlib 缓存模式，Lean 4.24.0），全新临时目录，退出状态 0，总耗时约 7 分钟（含依赖下载）。首次因 /tmp 空间不足失败，换 TMPDIR 后成功，与证明无关。
- 结果：13 个项目模块，53 个公开定理 + 10 个公开定义；axioms.log 63/63 条目核对通过，全部公理依赖在 propext / Classical.choice / Quot.sound 内；独立命题重述探针 7/7 通过；内核重放 PASS（113 declarations, 102 theorem entries）。
- 命题对齐：dhl_conjecture12 直接以 Fin n、生成集幂集并与反链条件写出原题；总量界 |K| ≤ (1 + (2^{2r-2}-1)/C(2r-1,r)) t + 1 与猜想 12 一致，t=0 空族允许；逐层邻域界与锐性构造在包内。未发现弱化或额外假设。
- 限制：缓存模式使用官方 mathlib 缓存（已校验哈希），项目 13 模块全源码编译；不是同行评审，未做原创性查新。
- 保密：全程本机，未上传、未公开、未投稿。
