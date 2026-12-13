"""Independent finite sanity check for Sun's U sequence. No Lean definitions are used."""
from math import isqrt


def eligible(a, p):
    disc = (a*a - 4) % p
    if not disc:
        return False
    symbol = 1 if pow(disc, (p-1)//2, p) == 1 else -1
    limit = (p-symbol)//2
    prev, cur = 0, 1
    seen = set()
    for _ in range(limit):
        if cur in seen:
            return False
        seen.add(cur)
        prev, cur = cur, (a*cur - prev) % p
    return True


def main():
    count, pairs, passed = 0, 0, []
    for p in range(3, 1001, 2):
        if any(p % k == 0 for k in range(3, isqrt(p) + 1, 2)):
            continue
        count += 1
        for t in range(p):
            a = (2 - 27*(t**3-t)**2) % p
            actual = eligible(a, p)
            if actual != (p == 5 and t % 5 in (2, 3)):
                raise SystemExit(f"Disagreement at p={p}, t={t}")
            pairs += 1
            if actual:
                passed.append((p, t))
    print(f"Checked {count} odd primes through 1000 and all {pairs} pairs (p, t mod p).")
    print("Passing pairs:", passed)


if __name__ == "__main__":
    main()
