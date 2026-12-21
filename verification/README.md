# Verification record

The files here are raw outputs of local verification runs on 21 December 2026. Project modules were built from source with the third-party dependency cache already present. The Lean development does not use any CSV files or Python output as proof inputs.

| Run | Record | Result |
| --- | --- | --- |
| `lake build` | [build.txt](build.txt) | Built the 29 proof modules and the root import |
| `lake env lean Audit.lean` | [audit.txt](audit.txt) | All 18 selected declarations passed the transitive axiom check |
| `lake env leanchecker -v TreeVariance` | [kernel.txt](kernel.txt) | Replayed the 30 project modules, exit code 0 |
| `lake env python Recheck.py` | [export.txt](export.txt) | All six commands accepted a common proof export |
| Supplementary computations | [arithmetic.txt](arithmetic.txt), [trees.txt](trees.txt) | Exact rational comparisons and bounded enumeration |

## What the audit enforces

[Audit.lean](../Audit.lean) prints the definitions and statements before checking dependencies with `Lean.collectAxioms`. The allowlist consists of `propext`, `Classical.choice` and `Quot.sound`. An additional axiom in the transitive dependencies causes the command to fail. The exported theorems are proved without placeholders and without `native_decide`.

## Export replay

[Recheck.py](../Recheck.py) requires Python 3.10 or later and the optional checker binaries from the tested Lean distribution. It calls `leanexport` on the same 18 declarations and their dependencies. It prints the export size and SHA-256 digest, runs the checkers, then removes the temporary export. The stored digest identifies that run, since different exports can differ in declaration order.

The programs are `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`, `leanchecker-paranoid` and `leanchecker`. They share the exported input and some infrastructure. The run used the supported interchange format instead of passing compiled project files directly to alternative kernels. Absence of a checker executable will cause the optional step to fail.

## Interpreting the checks

The graph statements are the primary interface for comparison with the paper. Check the exact definitions of `TV.sets`, `TV.variance`, `TV.pathVal` and `TV.starVal`, then read the statements in the audit. Section 6 of the paper spells out how the finite graph model, moment recurrences and extremal conditions correspond.

These are local machine checks. No external referee, independent statement-faithfulness certificate or Lean comparator attestation is claimed.
