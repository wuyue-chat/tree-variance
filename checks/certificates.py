"""Exact checks for the finite comparisons in Sections 3-5 and Appendix A.

Run with Python 3.10 or later and assertions enabled. No imports from Lean.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Re-run without Python optimization (-O).")


def floor6(x):
    return x * 10**6 // 1


def branches():
    # Maximum vacancy, intercept and slope from Lemma 3.3.
    data = {
        'M': ('5/8', '.0797', '-.0375'), 'N': ('1', '.0797', '.0303'),
        'X': ('3/4', '.0937', '-.0847'), 'Y': ('1', '.0937', '-.0532'),
        'E': ('2/3', '.04333', '.02777')
    }
    data = {k: tuple(map(Q, row)) for k, row in data.items()}
    for edges in range(2):
        values = []
        for tags in combinations_with_replacement('MNXY', 3-edges):
            tags += ('E',)*edges
            r = prod(data[t][0] for t in tags)
            for p in (Q(0), r/(1+r)):
                values.append((sum(data[t][1]+data[t][2]*p for t in tags),
                               ''.join(tags), p))
        best = min(values)
        assert best[0] > Q('.19155')
        assert best[0] == [Q(249, 1250), Q(105657, 550000)][edges]
        print(len(values)//2, 'triples, minimum, types and endpoint:', *best)

    for row in [('.1316', '-.04612', '.343'), ('.0797', '.0422', '.25'),
                ('.1089', '-.00975', '.367'), ('.0937', '.0194', '.343'),
                ('.0976', '.0042', '.35')]:
        a, b, k = map(Q, row)
        bounds = [2*(Q('.04333') + Q('.02777')*p) + (1-p)*a + p*b
                  + p*(1-p)*(Q(2, 3)-k)**2 for p in (Q(2, 11), Q(4, 13))]
        assert min(bounds) > Q('.19155')
        print('Two edges, lower endpoints times 10^5, rounded down:',
              *(x*10**5 // 1 for x in bounds))


def scalar():
    # Left minus right in (4.4) and (4.5), with the positive part active.
    for a, b, c in [(Q(8, 5), Q(5, 6), 4), (Q(1), Q(1), 10)]:
        w = [Q(1, factorial(i)) for i in range(7)]
        w[0] += 1 - a*c*b*b
        w[1] += a*(c*Q(3, 2)*b-1)
        w[2] -= a*c*Q(9, 16)
        t = Q(7, 2)
        high = [sum(w[i]*comb(i, j)*t**(i-j) for i in range(j, 7)) for j in range(7)]
        low = [sum(w[i]*comb(i, r)*t**r*comb(6-i, j-r)
                   for i in range(7) for r in range(min(i, j)+1)) for j in range(7)]
        for row in (high, low):
            assert min(row) > 0
            assert all((46080*x).denominator == 1 for x in row)
            print('A.1 coefficients:', *(46080*x for x in row))


def star(k):
    q = Q(1, 1+2**k)
    return (1-q)*k/4 + q*(1-q)*(1-Q(k, 2))**2


def small_stars():
    for k in range(1, 9):
        f = star(k)
        g = Q(k+1, 4)-f
        assert Q('.21') <= g <= Q('.35')
        if k >= 4:
            assert g <= Q('.254')
        q = Q(1, 1+2**k)
        a = q*(1-Q(k, 2))
        ell = q/(1-q/2)
        neg = max(Q(0), -a)
        correction = max(Q(0), a-Q(3, 4)*ell)**2/ell + neg/2 + Q(3, 5)*neg**2/ell
        margin = Q(k+1, 4) - max(f, Q(k, 4)) - correction
        assert margin >= Q('.15')
    for start, b, offset in [(2, Q(1), Q(5, 6)), (1, Q(3, 5), Q('.45'))]:
        for k in range(start, 7):
            x = Q(k, 2)-offset
            assert b*(Q(8, 5)*x*x+x/2) <= Q('.17')*(b+2**k)
    print('Small rooted stars and both finite cases of Lemma 4.4 passed.')


def delta(k, l, j):
    # The second center is the branch root (j=0) or its child (j=1).
    q = Q(1, 1+2**l)
    a = q*(1-Q(l, 2))
    v, v0 = star(l), Q(l, 4)
    if j:
        q = (1-q)/(2-q)
        a = q*(1-a)
        v, v0 = star(l+1), v
    p = (1-q)/(1-q+2**k)
    w = p*(1-p)*(1-Q(k, 2)-a)**2
    return star(k+l+1+j) - (1-p)*(Q(k, 4)+v) - p*v0 - w


def pairs():
    print('A.2: l followed by (minimizer, scaled floor) for D0, D1 and Gamma')
    best = [[], [], []]
    for l in range(1, 10):
        line = [l]
        for j in range(3 if l < 9 else 2):
            values = []
            for k in range(1, l+1):
                gap = (delta(k, l, j) if j < 2
                       else star(k+l)+Q(1, 4)-star(k)-star(l))
                values.append((gap, k, l))
            best[j].extend(values)
            g, i, _ = min(values)
            line.extend([i, floor6(g)])
        print(*line)
    expected = [(Q(327071181, 1804923362), 6, 6),
                (Q(13416563815200, 74942973755521), 5, 5),
                (Q(51157296513, 283673412100), 6, 6)]
    for rows, claim in zip(best, expected):
        assert min(rows) == claim
        print(len(rows), 'pairs, exact minimum and arguments:', *claim)


if __name__ == '__main__':
    branches()
    scalar()
    small_stars()
    pairs()
    print('PASS. All comparisons use exact fractions.')
