# Exact arithmetic and finite tests

Use Python 3.10 or later with assertions enabled. Run the commands from the root of the repository. Only the last script uses a third-party package.

```sh
python checks/witnesses.py
python checks/activity.py
python checks/certificates.py
python checks/partitions.py
python -m pip install -r checks/requirements.txt
python checks/trees.py --through 19
```

| Script | Method and output |
| --- | --- |
| [witnesses.py](witnesses.py) | Enumerates all subsets of each of the four witness graphs. [witnesses.json](witnesses.json) gives the edges, counts by size and exact moments. The keys T7 and T13 denote U and W in the paper. |
| [activity.py](activity.py) | Verifies the two-point comparison at activities 1 and 11/10 using the enumerated counts from Section 1.2. |
| [certificates.py](certificates.py) | Checks the affine and quadratic endpoint bounds, the two polynomial expansions, small rooted stars and the 45 + 45 + 36 comparisons in Appendix A. |
| [partitions.py](partitions.py) | Uses binomial counts and integer scaling to examine 1,295,970 partitions of orders 1 through 50. [partitions.csv](partitions.csv) has one row for each of the 1,275 pairs of order and component count. |
| [trees.py](trees.py) | Uses NetworkX 3.4.2 and an integer moment recurrence to check 522,959 unlabeled trees. Compares the moments to direct enumeration through order 11, and checks the candidate in Appendix B at each order from 7 through 19. The default run regenerates [trees.csv](trees.csv). |

In the CSV tables a dash means no alternative is available. Rational numbers are stored as text. In the tree table the example columns use graph6 encoding. The last two columns count trees attaining the global lower or upper gap for each order. The two positive-gap columns of the partitions table concern the best value for each partition, compared across partitions with fixed order and component count.

The last script writes a row as each order finishes. Setting `--through` to a smaller value overwrites the local table with a shorter one. Run the default full check to restore the full table.
