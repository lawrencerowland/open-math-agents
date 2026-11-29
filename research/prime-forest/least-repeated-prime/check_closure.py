"""Exact finite check for the bounded-repeated-prime argument in the 19423 branch.

Python 3 standard library only. All prime labels must pass each Fermat test.
Composites that pass the tests are allowed throughout. Every abundance endpoint
and threshold is a rational. The cutoff is 2·10^13.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from heapq import heapify, heappop, heappush
from itertools import combinations
from math import prod

X = 2*10**13
FLOOR = 126943
SMALL = (3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423)
FRESH = (223, 3967, 8191, 19423)
BASE = prod(Fraction(p + 1, p) for p in SMALL)
HIGH = 2 / BASE
OMITTED_SUM = Fraction(1, X) + Fraction(8, X - 1) + Fraction(8, 3 * (X - 1))
REPEATED_CAP = 1 + Fraction(1, 25000 * X)
ALLOWANCE = 1 + Fraction(20, X)
LOW = HIGH / (1 + Fraction(1, 2**48)) / ALLOWANCE


@cache
def possible_prime(n):
    """Each rejection has a divisor or a failure of Fermat's necessary test."""
    assert n > 37
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % a == 0 or pow(a, n - 1, n) != 1:
            return False
    return True


@cache
def factor(p):
    return Fraction(p + 1, p)


@cache
def cap(p):
    return Fraction(p + 1, p - 1)


@cache
def coarse(p):
    """For a short parent 2p−1 or a jump of ratio at least eight."""
    if p >= X:
        return cap(p)
    first = 2 * p - 1
    if possible_prime(first):
        return factor(p) * coarse(first)
    return factor(p) * cap(8 * p - 1)


def subsets(values):
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def multipliers(allowed, stop):
    values = []
    for divisors in subsets(allowed):
        m = 2 * prod(divisors)
        while m <= stop:
            values.append(m)
            m *= 4
    return sorted(values)


def terminal_labels():
    labels = {}
    for divisors in subsets(FRESH):
        m = 2 * prod(divisors)
        while m - 1 < X:
            r = m - 1
            if r >= FLOOR and possible_prime(r):
                labels[r] = frozenset(divisors)
            m *= 4
    return labels


def root_sets(labels, roots, offset=0, used=frozenset(), chosen=()):
    if offset == len(roots):
        yield chosen, used
        return
    r = roots[offset]
    yield from root_sets(labels, roots, offset + 1, used, chosen)
    if not (used & labels[r]):
        yield from root_sets(labels, roots, offset + 1, used | labels[r], chosen + (r,))


def close_upwards(roots, used):
    """Every actual large simple prime below X lies in this closure."""
    multip = multipliers(sorted(set(FRESH) - used), (X + 1) // FLOOR)
    pending = list(roots)
    heapify(pending)
    seen = set(roots)
    earlier = []
    parents = defaultdict(set)

    def add(children):
        child_product = prod(children)
        for m in multip:
            q = m * child_product - 1
            if q >= X:
                break
            if not possible_prime(q):
                continue
            for r in children:
                parents[r].add(q)
            if q not in seen:
                seen.add(q)
                heappush(pending, q)

    while pending:
        p = heappop(pending)
        add((p,))
        for q in earlier:
            if 2 * p * q - 1 >= X:
                break
            add((p, q))
        earlier.append(p)
    return parents, len(seen)


def unresolved(tips, lo, hi, parents, visits):
    """Partition by the next selected parent, bounding each unexamined tail.

    A None tip marks a path with no further labels below X. Its upper bound
    includes cap(X), which also covers a path ending at its last known label.
    """
    visits[0] += 1
    if hi < LOW or HIGH < lo:
        return False
    active = [i for i, r in enumerate(tips) if r is not None]
    if not active:
        return True
    index = min(active, key=lambda i: tips[i])
    r = tips[index]
    rest = list(tips)
    rest[index] = None
    base = hi / cap(r) * factor(r)
    if unresolved(rest, lo, base * cap(X), parents, visits):
        return True
    for p in sorted(parents[r]):
        rest[index] = p
        if unresolved(rest, lo * factor(p), base * cap(p), parents, visits):
            return True
    return False


def verify():
    assert 2 * FLOOR**3 - 1 >= X
    assert REPEATED_CAP / (1 - OMITTED_SUM) < ALLOWANCE
    labels = terminal_labels()
    count = selected = largest = 0
    visits = [0]
    for roots, used in root_sets(labels, sorted(labels)):
        count += 1
        if prod(coarse(r) for r in roots) < LOW or prod(factor(r) for r in roots) > HIGH:
            continue
        selected += 1
        parents, size = close_upwards(roots, used)
        largest = max(largest, size)
        if unresolved(roots, prod(factor(r) for r in roots), prod(cap(r) for r in roots), parents, visits):
            raise ValueError(f"Unresolved terminal set: {roots}")
    print(f"Cutoff {X}; {len(labels)} eligible labels; {count} terminal sets; "
          f"{selected} passed the coarse test; largest closure {largest}; "
          f"{visits[0]} exact interval checks; no compatible set.")


if __name__ == "__main__":
    verify()
