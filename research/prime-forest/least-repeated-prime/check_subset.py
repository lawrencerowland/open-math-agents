"""Independently replay the all-terminal-count subset search with exact rationals."""
from fractions import Fraction

from check_closure import FRESH, HIGH, X, close_upwards, factor, terminal_labels


def verify():
    roots = terminal_labels()
    parents, _ = close_upwards(roots, set())
    nodes = sorted(set(roots).union(*parents.values()))
    low = HIGH / (1 + Fraction(1, 2**48)) / (1 + Fraction(400, X))

    # Each suffix cap rounds up after each factor, just as in the Lean table.
    scale = 10**24
    suffix = [scale] * (len(nodes) + 1)
    for i in range(len(nodes) - 1, -1, -1):
        p = nodes[i]
        suffix[i] = ((p + 1) * suffix[i + 1] + p - 1) // p

    required = {p: {q for q in nodes if (p + 1) % q == 0} for p in nodes}
    used = {
        p: required[p] | {q for q in FRESH if (p + 1) % q == 0}
        for p in nodes
    }
    visits = 0

    def search(i, chosen, spent, weight):
        nonlocal visits
        visits += 1
        if weight > HIGH or weight * suffix[i] < low * scale:
            return
        if i == len(nodes):
            raise ValueError(f"Subset in the target interval: {sorted(chosen)}")
        p = nodes[i]
        search(i + 1, chosen, spent, weight)
        if required[p] <= chosen and spent.isdisjoint(used[p]):
            search(i + 1, chosen | {p}, spent | used[p], weight * factor(p))

    search(0, set(), set(), Fraction(1))
    print(f"{len(nodes)} labels; {visits} search states; no compatible subset.")


if __name__ == "__main__":
    verify()
