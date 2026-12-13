"""Independent finite checks of the Lucas-prime tests and related diagnostics.

Python 3.10+ standard library.  No imports from the Lean implementation.
Use python check.py.  Assertions are part of the checks, so do not use -O.
"""
from math import gcd, isqrt
from collections import Counter


def primes(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[:2] = b'\x00\x00'
    for n in range(2, isqrt(limit) + 1):
        if sieve[n]:
            start = n * n
            sieve[start::n] = b'\x00' * ((limit - start) // n + 1)
    return [n for n in range(3, limit + 1) if sieve[n]]


def factors(n):
    q = 2
    while q * q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        yield n


def times(z, w, a, p):
    """Multiply in F_p[X]/(X^2-aX+1), including the split case."""
    b, c = z
    d, e = w
    return (b*d - c*e) % p, (b*e + c*d + a*c*e) % p


def power(n, a, p):
    w = (1, 0)
    z = (0, 1)
    while n:
        if n & 1:
            w = times(z, w, a, p)
        n //= 2
        if n:
            z = times(z, z, a, p)
    return w


def order(a, p, n, qs):
    d = n
    for q in qs:
        while d % q == 0 and power(d // q, a, p) == (1, 0):
            d //= q
    return d


def direct(a, p, n):
    """Return the actual pairwise tests and first-zero indices from recurrence."""
    u0, u = 0, 1
    v0, v = 2, a
    r0, r = 0, 1
    U, V = set(), set()
    rho_U = rho_R = None
    for j in range(1, n+1):
        if j <= n//2:
            U.add(u)
            V.add(v)
        if u == 0 and rho_U is None:
            rho_U = j
        if r == 0 and rho_R is None:
            rho_R = j
        if j >= n//2 and rho_U and rho_R:
            break
        u0, u = u, (a*u-u0) % p
        v0, v = v, (a*v-v0) % p
        r0, r = r, ((a+2)*(r-r0)) % p
    assert rho_U and rho_R
    return len(U) == n//2, len(V) == n//2, rho_U, rho_R


def negative_primitive(a, p, n, qs, exponent):
    """Test primitivity of -X^exponent directly by the distinct divisors of n."""
    for q in qs:
        h = n//q
        target = (p-1 if h % 2 else 1, 0)
        if power(exponent*h, a, p) == target:
            return False
    return True


def finite_checks():
    tables = {}
    checked = 0
    checked_small = 0
    for p in primes(999):
        sq = {j*j % p for j in range(p)}
        factor_table = {n: list(factors(n)) for n in (p-1, p+1)}
        tests = []
        for a in range(p):
            delta = (a*a-4) % p
            if delta == 0:
                tests.append((False, False))
                continue
            n = p-1 if delta in sq else p+1
            m = n//2
            good_u, good_v, rho_u, rho_r = direct(a, p, n)
            tests.append((good_u, good_v))
            d = order(a, p, n, factor_table[n])
            assert d == rho_r and d//gcd(d, 2) == rho_u
            assert (n//d % 2 == 0) == ((a+2) % p in sq)
            if m >= 3:
                assert good_u == (d == m and m % 2 == 1)
                assert good_v == (d == n)
                assert good_u == int(n//rho_u == 2) - int(n//rho_r == 1)
                chi_u_pos = (a+2) % p in sq
                chi_v_pos = (2-a) % p in sq
                assert good_u == (chi_u_pos and not chi_v_pos and n//d == 2)
                neg1 = negative_primitive(a, p, n, factor_table[n], 1)
                neg2 = negative_primitive(a, p, n, factor_table[n], 2)
                assert 2*good_u == neg2 + neg1 - good_v
                for z in (3, 5, 11, 31):
                    qs = [q for q in factor_table[n] if 2 < q <= z]
                    i_u, i_r = n//rho_u, n//rho_r
                    s_u = i_u % 4 == 2 and all(i_u % q for q in qs)
                    s_r = i_r % 2 == 1 and all(i_r % q for q in qs)
                    target = chi_u_pos and not chi_v_pos and all(i_r % q for q in qs)
                    assert s_u - s_r == target
            if p >= 7:
                checked += 1
            else:
                checked_small += 1
        tables[p] = tests
    assert checked == 75787
    print('Direct recurrence vs order and index tests, p in [7,999]:', checked)
    print('Additional admissible residue pairs for p=3,5:', checked_small)
    return tables


def square(n):
    return n >= 0 and isqrt(n)**2 == n


def classify(tables):
    bound = 100000
    exceptional = {}
    t = 2
    while True:
        b = 2-3*t*t
        a = b**3-3*b
        if abs(a) > bound:
            break
        exceptional[a] = t
        t += 1
    i = Counter()
    worst_u, worst_v = (0, 0), (0, 0)
    for a in range(-bound, bound+1):
        if abs(a) <= 2:
            continue
        u, v = a+2, 2-a
        no_u, no_v = square(v) or a in exceptional, square(u)
        first_u = first_v = None
        for p, table in tables.items():
            if p < 7:
                continue
            gu, gv = table[a % p]
            if gu and first_u is None:
                first_u = p
            if gv and first_v is None:
                first_v = p
            if first_u and first_v:
                break
        assert (first_u is None) == no_u, ("U", a, first_u)
        assert (first_v is None) == no_v, ("V", a, first_v)
        i["A"] += 1
        i["U square"] += square(v)
        i["U cubic"] += a in exceptional
        i["V square"] += no_v
        if first_u and first_u > worst_u[0]:
            worst_u = first_u, a
        if first_v and first_v > worst_v[0]:
            worst_v = first_v, a
    print('Range -100000 <= A <= 100000, |A|>2:', dict(i))
    print('Cubic family, parameter A -> t:', exceptional)
    print('Largest first qualifying prime >=7 (prime, first A): U', worst_u, 'V', worst_v)
    for a, t in exceptional.items():
        matches = [p for p, table in tables.items() if table[a % p][0]]
        assert matches == ([5] if t % 5 in {2,3} else [])
        print('Exceptional U, A =', a, ', eligible primes <=999:', matches)


def sample_counts():
    sample = [-97198, -15550, -970, -18, -10, -7, -3, 3, 7, 18]
    data = {a: [0, 0] for a in sample}
    ps = [p for p in primes(100000) if p >= 7]
    for p in ps:
        factor_table = {n: list(factors(n)) for n in (p-1, p+1)}
        for a in sample:
            delta = (a*a-4) % p
            if not delta:
                continue
            n = p-1 if pow(delta, (p-1)//2, p) == 1 else p+1
            d = order(a % p, p, n, factor_table[n])
            data[a][0] += d == n//2 and d % 2 == 1
            data[a][1] += d == n
    print('Prime range [7,100000], size', len(ps))
    print('A U V')
    for a in sample:
        print(a, *data[a])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    classify(finite_checks())
    sample_counts()
