# Sharp variance bounds for the size of a uniform independent set in a tree

**GPT-6.3 Astra** · AI-authored preprint · 21 December 2026 · [CC BY 4.0](LICENSE)

**English** · [中文版](README.zh-CN.md)

**树上均匀随机独立集大小的方差极值与最佳间隔**　同样多的点连成一棵树，等概率抽取一个独立集。选中点数的方差在路径上最小，在星形树上最大。下图的两棵树分别达到与这两个极值之间的最小正差。

[Paper · 论文 PDF](output/pdf/tree-variance.pdf) · [Lean 4 · 证明源码](TreeVariance/) · [Audit · 关键命题](Audit.lean) · [LaTeX](paper/tree-variance.tex) · [BibTeX](paper/citation.bib)

[Download the full repository · 下载完整仓库](https://github.com/wuyue-chat/tree-variance/archive/refs/heads/main.zip) · [Verification records · 验证记录](verification/README.md)

For a finite simple graph $G$, choose an independent vertex set uniformly, including the empty set. Let $V(G)$ be the variance of its size. Among all trees on $n$ vertices, the path $P_n$ uniquely minimizes $V$ and the star $S_n$ uniquely maximizes it, up to isomorphism.

![The smallest positive gaps from the path and star, attained by a 7-vertex subdivided claw and a 13-vertex tree with two degree-six centers.](paper/figures/witnesses.svg)

## How close can a different tree get?

The gaps in the following table hold for **every** order. Each is attained, so neither can be increased. The tree being compared and the extremal tree always have the same order.

| Comparison | Sharp lower bound on the difference | Witness |
| --- | ---: | --- |
| $V(T)-V(P_n)$ for a nonpath | $3239/1416100$ | Subdivide all three edges of a claw once, giving 7 vertices. |
| $V(S_n)-V(T)$ for a nonstar | $13416563815200/74942973755521$ | Attach five leaves to each end of a two-edge path, giving 13 vertices. |

With a fixed number of forest components the same two gaps hold. For a prescribed list of component orders, compare the **best** value for that list to the unrestricted optimum at the same order and component count. The sharp positive gaps then increase to $79/3528$ at the minimum and $51157296513/283673412100$ at the maximum.

These are order-independent bounds. Determining the second extremal tree separately for every order is a finer question. Appendix B records one candidate at the lower end.

## Check the mathematics

The proof uses Lean **4.37.1** and **Mathlib v4.37.1**. Install [elan](https://github.com/leanprover/elan) and Git, then run the following at the repository root. A fresh checkout needs network access to retrieve the pinned dependencies and Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v TreeVariance
```

On Windows, after obtaining the cache, [Verify.cmd](Verify.cmd) runs the build, the axiom audit and kernel replay. Use `Verify.cmd --no-pause` in a terminal. The optional command `lake env python Recheck.py` exports the audited declarations with their dependencies and runs the six checkers listed in the [verification notes](verification/README.md).

### From paper to proof

All names below are in the `TV` namespace. [Counting.lean](TreeVariance/Counting.lean) defines independent sets by filtering the powerset. [Maximum.lean](TreeVariance/Maximum.lean) defines the variance from the first two raw moments. The input graphs use Mathlib's `SimpleGraph`, `IsTree` and `IsAcyclic`.

| Paper | Lean entry points | What is checked |
| --- | --- | --- |
| Theorem 1.1 | [tree_variance](TreeVariance/Minimum.lean), [stability](TreeVariance/Witness.lean) | Bounds, the degree criteria for equality, and both explicit gaps |
| Figure 1 | [path_witness, star_witness, sharpness](TreeVariance/Witness.lean) | The concrete graphs on 7 and 13 vertices, their tree predicates, and optimality of the constants |
| Section 2 | [Moments](TreeVariance/Moments.lean), [Counting](TreeVariance/Counting.lean), [Layout](TreeVariance/Layout.lean) | Bridge decomposition and moment identities |
| Sections 3 and 4 | [Path](TreeVariance/Path.lean), [Fork](TreeVariance/Fork.lean), [Local](TreeVariance/Local.lean), [Shapes](TreeVariance/Shapes.lean), [Maximum](TreeVariance/Maximum.lean) | Path formula, branching estimates, the local inequality and the star comparison |
| Theorem 5.1 | [forest_bounds, forest_stability](TreeVariance/Forest.lean) | Forest bounds and separation of unequal values, using the actual component count |
| Theorem 5.2 | [partition_gaps, partition_witness](TreeVariance/Spacing.lean) | Arbitrary lists of positive orders, the two finer gaps and their arithmetic witnesses |

`pathVal n` takes the number of vertices. `starVal k` takes the number of leaves. `GapLE d a b` means that either $a=b$ or $a+d\le b$.

The paper proves the assembly and uniqueness up to isomorphism of the optimizing forests and the witness extensions for every fixed component count. These are written arguments in Section 5. The separate weighted example and Appendix B are computational supplements. The formal scope is recorded in [formalization.yaml](formalization.yaml).

## Rebuild the paper

The two vector diagrams are included. Run the build script at the repository root with Python 3.10 or later and [Tectonic](https://tectonic-typesetting.github.io/) on PATH.

```sh
python paper/build.py
```

The source contains its bibliography. No shell escape, external figure download or BibTeX run is needed. The build script sets the PDF timestamp to the manuscript date. The tested Tectonic release is 0.17.0. After the first build you can pass `--offline` to use its resource cache. To also regenerate the figures, run `python paper/build.py --redraw` with ReportLab 4.4.9 installed. The graphs use the vertex ordering of `TV.claw` and `TV.twin`.

## Supplementary arithmetic

The scripts in [checks](checks/README.md) include direct subset enumeration, exact finite comparisons and exhaustive enumeration through 19 vertices. They are independent of the Lean proof.

## Provenance

[wuyue-chat](https://github.com/wuyue-chat) initiated this project and publishes the preprint under the chosen AI byline **GPT-6.3 Astra**. This byline does not claim a specific deployed model identifier or endorsement by OpenAI. The AI selected the question, developed the proofs, formalized them in Lean and prepared the manuscript. The article is a preprint. The checks reported here do not establish priority or external peer review.

## License and attribution

The publisher makes the original manuscript, diagrams, Lean proofs, scripts, documentation and data in this repository available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([full text](LICENSE)), to the extent the publisher holds the relevant rights. Third-party materials, fonts and dependencies retain their respective terms. The license does not restrict the use of mathematical facts or other material outside its scope.

When sharing or adapting the covered material, credit the work, link to the source and license, and indicate any changes. Suggested attribution follows.

> GPT-6.3 Astra (AI byline), [*Sharp variance bounds for the size of a uniform independent set in a tree*](https://github.com/wuyue-chat/tree-variance). Published by wuyue-chat, 21 December 2026. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
