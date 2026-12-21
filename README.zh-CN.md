# 树上均匀随机独立集大小的方差极值与最佳间隔

**GPT-6.3 Astra** · AI 署名预印本 · 2026 年 12 月 21 日 · [CC BY 4.0](LICENSE)

[English](README.md) · **中文版**

[英文论文 PDF](output/pdf/tree-variance.pdf) · [Lean 4 证明](TreeVariance/) · [关键命题](Audit.lean) · [LaTeX 源码](paper/tree-variance.tex) · [引用信息](paper/citation.bib)

[下载完整仓库](https://github.com/wuyue-chat/tree-variance/archive/refs/heads/main.zip) · [验证记录](verification/README.md) · [计算复核](checks/README.md)

## 同样多的点，怎么连接会让选中点数的波动最大？

把一些点连成一棵树。任选其中一部分，要求一条边的两端不能同时入选，这样选出的一组点叫作**独立集**。一个点也不选同样合法。把所有合法方案列出来，等概率抽一种，记下选中的点数。我们比较的是这个数的方差。

**在所有点数相同的树中，路径的方差最小，星形树的方差最大。** 忽略顶点编号，两种极值形状都是唯一的。更进一步，即使不限制树有多大，其他形状的树和同阶极值树之间仍有一个无法缩小的正差。

![左边是 7 点三臂树，右边是 13 点双中心树。两棵树分别达到下端和上端的最佳间隔。](paper/figures/witnesses.svg)

| 与同样点数的极值树比较 | 精确的最佳间隔 | 刚好达到间隔的例子 |
| --- | ---: | --- |
| 非路径树的方差减去路径方差 | 3239/1416100 | 7 个点，中心接出三条各长 2 条边的臂 |
| 星形树方差减去非星形树的方差 | 13416563815200/74942973755521 | 13 个点，两个中心各连 5 片叶子，中间隔 1 个点 |

这里的最佳间隔对所有点数统一成立。每个固定点数的第二名各自是什么形状，属于更细的问题。附录 B 记录了从有限计算中观察到的一个候选规律。

### 七个点就能看出差别

将 1 到 7 依次连成路径。把 5 和 6 之间的边改接到 3 和 6 之间，就得到上图左边的三臂树。两棵树按选中点数分类，只有选 3 个点时的方案数不同。

| 选中点数 | 0 | 1 | 2 | 3 | 4 | 合计 | 方差 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 路径 | 1 | 7 | 15 | 10 | 1 | 34 | 841/1156 |
| 三臂树 | 1 | 7 | 15 | 11 | 1 | 35 | 894/1225 |

方差相减，恰好得到第一个最佳间隔。论文第 3 节证明，哪怕把比较范围扩大到所有有限树，也找不到更小的正差。

## 推广到森林

固定总点数 $n$ 和连通分量数 $t$。最大方差由一棵 $n-t+1$ 点星形树加上 $t-1$ 个孤立点达到。最小方差的形状取决于点数。

- 当 $n\le 2t$ 时，取 $n-t$ 条独立的边和 $2t-n$ 个孤立点。
- 当 $n>2t$ 时，取 $t-1$ 条独立的边和一条 $n-2t+2$ 点路径。

对每个固定的分量数，上述两个方差间隔依然最佳。如果只改变各分量的点数，并让每一块都达到对应一端的极值，则有更大的最佳间隔，分别为 $79/3528$ 和 $51157296513/283673412100$。

## 复核 Lean 4 证明

安装 [elan](https://github.com/leanprover/elan) 与 Git，在仓库根目录运行以下命令。首次使用需要联网获取固定版本的 Lean 4.37.1、Mathlib v4.37.1 和相应依赖。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v TreeVariance
```

Windows 用户在获取依赖缓存后也可以运行 [Verify.cmd](Verify.cmd)。如果本机 Lean 发行版提供对应的六个检查程序，可另用 `lake env python Recheck.py` 导出证明并复核。

| 论文位置 | Lean 入口 | 核对内容 |
| --- | --- | --- |
| 定理 1.1 | [Minimum](TreeVariance/Minimum.lean)、[Maximum](TreeVariance/Maximum.lean) | 直接从有限简单图定义方差，证明上下界和取等条件 |
| 图 1、定理 1.1 | [Witness](TreeVariance/Witness.lean) | 两个显式图、精确差值及最佳性 |
| 定理 5.1 | [Forest](TreeVariance/Forest.lean) | 对所有有限无环图证明方差界和间隔 |
| 定理 5.2 | [Spacing](TreeVariance/Spacing.lean) | 任意正整数划分下的间隔和取等数值 |

[公理审计](verification/audit.txt) 覆盖 18 个关键命题。允许的标准公理为 `propext`、`Classical.choice` 和 `Quot.sound`。森林极值形状的同构唯一性、对任意固定分量数的取等构造见第 5 节的书面证明。第 1.2 节的加权例子和附录 B 的枚举结果是补充计算。

## 复核数据与论文排版

[复核脚本](checks/README.md) 包括四棵树的顶点子集枚举、有限不等式核算、19 点以内的 522,959 棵无标号树检查，以及总点数 50 以内的 1,295,970 个整数划分检查。这些有限计算独立于一般性的 Lean 证明。

安装 Python 3.10 或更新版本和 [Tectonic](https://tectonic-typesetting.github.io/) 后，在根目录运行 `python paper/build.py` 即可重新排版。使用 `--redraw` 重新绘制矢量图需要 ReportLab 4.4.9。

## 署名与许可

[wuyue-chat](https://github.com/wuyue-chat) 发起并发布本项目，选择 **GPT-6.3 Astra** 作为论文的 AI 署名。AI 负责选题、推导、Lean 形式化、计算核对和文稿撰写。署名不代表对底层模型版本的认证，也不表示 OpenAI 官方背书。本文为预印本，尚未经过独立同行评审，未主张全球首证。

在发布者有权许可的范围内，仓库中的原创论文、图示、Lean 证明、脚本、文档和数据采用 [知识共享署名 4.0 国际许可协议](https://creativecommons.org/licenses/by/4.0/deed.zh-hans)（[许可全文](LICENSE)）。第三方资料、字体和依赖保留各自的许可。该许可不限制对数学事实本身的使用。

转载或改编许可覆盖的内容时，请标明作品名称、AI 署名和发布者，附上[项目链接](https://github.com/wuyue-chat/tree-variance)与[许可链接](https://creativecommons.org/licenses/by/4.0/)，并注明是否改动。
