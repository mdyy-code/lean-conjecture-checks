"""Finite checks for Counterexample.md. All variable indices start at zero."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O so that assertions are enabled.")
    X = range(17)
    rows, radicals = {}, set()
    totals = [0, 0, 0]
    weights = [Fraction(0)] * 34
    for r in range(3):
        for R in combinations(X, r):
            labels = combinations(X, 5)
            remaining = [i for i in X if i not in R]
            for B in combinations(remaining, 4 - 2*r):
                T = B if r == 0 else next(labels) if r == 1 else tuple(range(6))
                assert len(T) == 4 + r and len(set(T)) == len(T)
                # Each key is a variable, each value its pure-power exponent.
                row = {i: 2 if i in B else 1 for i in remaining}
                row.update({17+j: 5 for j in T})
                support = frozenset(row)
                assert len(support) == 21 and support not in radicals
                radicals.add(support)
                rows[R, B] = row
                totals[r] += 1
                assert any(row.get(i) == 1 for i in range(5))
                assert sum(2 // w for i, w in row.items() if i < 17) == 30
                if r == 0:
                    for i, w in row.items():
                        weights[i] += Fraction(1, w)
    assert totals == [2380, 2040, 136]
    assert len(rows) == len(radicals) == 4556

    checked = 0
    for degree in range(5):
        for word in combinations_with_replacement(range(34), degree):
            z = [0] * 34
            for j in word:
                z[j] += 1
            R = tuple(i for i in X if z[i] >= 2)
            B = [i for i in X if z[i] == 1]
            extra = 4 - 2*len(R) - len(B)
            assert 0 <= extra <= 4
            B.extend([i for i in X if z[i] == 0][:extra])
            row = rows[R, tuple(sorted(B))]
            assert all(z[i] < w for i, w in row.items())
            checked += 1
    assert checked == comb(38, 4) == 73815

    avg = [w / totals[0] for w in weights]
    assert avg == [Fraction(15, 17)]*17 + [Fraction(4, 85)]*17
    value = Fraction(34, 30)
    proposed = Fraction(5 + 21 - 1, 21 + 1)
    assert 1 / max(avg) == value == Fraction(17, 15)
    assert proposed - value == Fraction(1, 330)
    print(f"PASS. {len(rows)} distinct supports of size 21, {checked} exclusions.")
    print(f"Certificates and averages agree. {value} < {proposed}, gap {proposed-value}.")


if __name__ == "__main__":
    main()
