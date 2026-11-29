# The least repeated odd prime in the 19423 branch

Let B be any upper bound on the number of terminal vertices in the prime forest. If z is the least odd prime whose square divides n, then

**25000 ≤ z ≤ 20000000000000 B.**

The Lean theorem uses the integer product identities and prime-factor hypotheses in `PrimeForestBranchBalance.Branch` together with the fact that a is the exact exponent of 2 in n. A second theorem gives |S| + 3 ≤ 20000000000000 B whenever S is the set of repeated odd primes and the branch's inequality |S| + 3 ≤ z holds for each member. [Theorem statements](PrimeForestLeastRepeated.lean) · [Source bundle](Erdos1052LeastRepeated.zip) · [Verification receipt](Erdos1052LeastRepeated-verification.txt)

The connection to the site’s Mathlib hypotheses and the subsequent results on long edges are recorded in the [site adapter](../site-adapter/README.md).

## Why the bound holds

Set X = 20000000000000 and suppose every repeated odd prime exceeds XB. Each extra prime p below X is built from the odd divisors of p+1. Four fixed primes can appear there, each at most once across the whole forest. Every other odd divisor that is prime must itself be a smaller vertex. Following this rule in increasing order puts all the possible small vertices in one table of 169 labels. Lean checks an explicit proper factor for each composite candidate that the construction discards.

If a listed label divides an actual successor p+1, it too must occur in the forest. To see why, take a prime divisor of the label. Such a divisor must be one of the four fixed primes or a smaller listed vertex. The table excludes the former possibility and contains no two different entries one of which divides the other. This lets the finite check enforce both the required children and the rule that two parents cannot spend the same simple prime.

The larger vertices have limited influence on the product of the factors (p+1)/p. Split the forest into disjoint paths, one per terminal. At most 169 paths start below X. The combined contribution of vertices at or above X on each such path is at most (X+1)/(X−1). Of the paths starting at or above X, at most B have a terminal successor divisible by a repeated prime, at most four more spend an available fixed prime, and the others start at distinct numbers of the form 2ⁱ−1 with odd i. The last contributions decrease geometrically. Together with the repeated prime powers, these estimates leave an allowance of at most 1 + 400/X for everything omitted from the small-vertex product.

The unitary-perfect identity now puts the product over selected table entries in a narrow rational interval. The checker traverses the entries in increasing order, discarding a branch when its product already exceeds the upper bound or even selecting every remaining entry cannot reach the lower bound. An independent replay counted 534 search states and no admissible subset. Lean proves both that every actual forest obeys the selection rules and that the finite check excludes every such subset. [Independent subset replay](check_subset.py)

The desk's H2 still asks for a bound on the number of parents with a long edge. One path can contain several such parents. Bounding the least repeated prime and the size of S leaves that step open. [Desk question](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H1.R1.H2)

## Earlier independent calculation

The original path-based calculation is preserved for comparison. It uses a separate enumeration from the Lean proof. [Python calculation](check_closure.py)

Put `X=(2 × 10¹³)` and suppose every such `z` exceeds `XB`. The checked terminal results give `B≥3`. For every `q∈Q` the odd factors of `q+1` must divide `n`, by the unitary factorization of `2n`. Among the ten fixed simple odd primes, only 223, 3967, 8191 and 19423 can still divide these successors. Each can occur at most once across all these successors. The other six already occur in fixed factors. All primes in `Q` and all four available labels equal 1 modulo 3.

A terminal `r<X` therefore has `r+1=2^i d`, with `i` odd and `d` the product of a subset of those four labels. The calculation keeps every possible prime of this form, and considers every subset of them in which a fixed label occurs only once. The primality filter checks only necessary conditions for primality. In this range a Fermat failure or a tested proper divisor excludes a label.

Fix a set of these terminals. For `q∈Q` below `X`, every other large odd prime factor of `q+1` lies in `Q` and is smaller than `q`. Each occurs only once. There can be at most two because `2·126943³−1≥X`. Consequently an upward construction from the chosen terminals includes every such `q`. From any one or two available smaller labels it generates `q+1` by multiplying by `2^i d`, with `i` odd and `d` a subset product of fixed labels unused on the terminals. It permits reuse across interior nodes, which enlarges the set tested. Processing the labels by increasing size includes every actual choice by induction.

Use the checked path partition with one path per terminal. A path starting at `r` has first factor `f(r)=(r+1)/r` and total factor at most `c(r)=(r+1)/(r−1)`. The coarse test either follows a candidate parent `2r−1` or bounds the next parent below by `8r−1`. If the short parent is possible, its single factor already exceeds `c(8r−1)`. The exact search then tries every retained parent below `X` and allows one alternative for a path ending or continuing at a parent at least `X`. That alternative bounds the remaining path factor between 1 and `c(X)`.

Complete paths with terminal at least `X` contribute at most the product of `1+2/(r−1)` over their terminals. Bound the sum of the increments in three groups.

- If the terminal successor contains a repeated prime, `r+1≥2z≥2(XB+1)`. At most `B` such paths contribute a total increment at most `1/X`.
- At most four remaining terminal successors contain a fixed odd label, giving total increment at most `8/(X−1)`.
- The other terminal successors are powers of two, with distinct odd exponents. The increments `2/(2^i−2)` decrease by at least a factor of four between successive exponents. Their sum is at most `8/(3(X−1))`.

Write `u=1/X+8/(X−1)+8/[3(X−1)]`. The product from these complete omitted paths is at most `1/(1−u)`. The spending bound for repeated primes gives their product at most `1+1/(25000X)`. Indeed, each increment `1/z^e` is at most `(5/z)/(5X)`, and dilution controls the excess of the product by the same factor. The two bounds multiply to less than `1+20/X`. This complete-path allowance is separate from the `c(X)` continuation already allowed on each enumerated small-terminal path.

Let `H=2/∏(1+1/p)` over the ten fixed odd primes. The unitary balance now requires the combined product on the selected small-terminal paths to lie between `H/[(1+2⁻⁴⁸)(1+20/X)]` and `H`. The standalone verifier found 24 eligible labels, 1512 terminal sets and 74 sets passing the coarse test. The largest upward construction had 56 labels. All 89206 exact interval checks together excluded every compatible set. Run `python3 check_closure.py` to reproduce this computation using Python's standard library.
