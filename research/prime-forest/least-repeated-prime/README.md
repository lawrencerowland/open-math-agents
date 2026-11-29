# A bounded repeated prime in the 19423 branch

Let `Q` be the additional simple odd primes in the branch, all at least 126943. Give `q` a child `r` whenever `r` in `Q` divides `q+1`. Assume there are at most `B` terminals. The following argument and exact Python calculation give a bound on at least one repeated prime. The local factor classification, geometric tail and repeated-prime dilution have been checked in Lean. The connection from every admissible forest to the entire executable search still needs an end-to-end Lean proof.

**Computer-assisted claim.** Some odd prime `z` with `z² ∣ n` satisfies `z ≤ (2 × 10¹³) B`.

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

The bound controls one repeated prime. Its exponent, the 2-adic exponent, the remaining repeated primes, and the total number of unary long steps still require control for the registered H2 theorem.

The principal [checked results and source bundle](../README.md) include the imports for the Lean files in this directory. The theorem `PrimeForestLocalExpansion.expansion_below` supplies the exact list form used by the closure. The remaining proof obligation is to carry that form through the exhaustive search and the partition of all omitted terminal paths.
