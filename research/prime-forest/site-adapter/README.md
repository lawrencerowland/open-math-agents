# The least repeated prime and long edges under the registered hypotheses

In the 19423 branch of Erdős problem 1052, let Q be the site's finite set of extra simple odd primes, S its set of repeated odd primes, and B an upper bound on the number of terminal vertices of Q. Write a for the exponent of 2 in n and e(z) for the exponent of z in n. A parent p has a long edge to r when r divides p+1 and 4r ≤ p+1.

## The Mathlib connection

The least member z of S satisfies 25000 ≤ z ≤ (2 × 10¹³)B. The branch also gives |S| + 3 ≤ (2 × 10¹³)B. The proof now starts with the site's definition of a unitary-perfect number, splits its genuine factorization and unitary-divisor sum into the components used by the certificate, and identifies the two definitions of a terminal. The theorem `PrimeForestSite.desk_least` applies directly to the registered hypotheses. Lean also checked `PrimeForestSite.registered_iff` against the imported upstream H2. It proves H2 is equivalent to the same long-edge claim with the least-prime and cardinality bounds available as hypotheses. [Equivalence to the registered H2](PrimeForestRegisteredH2.lean) [Finite-set bridge](PrimeForestDeskBound.lean) · [Earlier standalone certificate](../least-repeated-prime/README.md)

## One path

For a path from its largest prime p down to its terminal r, let h be the number of edges and L the number of long edges. Then h + 2L ≤ ⌊log₂((p−1)/(r−1))⌋, where the ratio can be rounded down before taking the logarithm. The extra cost of a long edge comes from the multiplication factor. Both vertices are 1 modulo 6, so (p+1)/child is 2 modulo 6. A long edge therefore has multiplier at least 8.

There is also a uniform theorem across different n. Remove the selected path from Q. Multiply all the simple prime labels left over, the ten fixed odd primes and the full repeated powers z^e(z) for z in S. Call the result R. For every K there exists N(K) such that every path with R ≤ K has at most N(K) edges. The same N works for every terminal count and every binary exponent a. [Checked path theorems](PrimeForestDeskLongEdges.lean)

The proof distinguishes two ways the top prime can be supplied. If an outside odd component supplies it, bounding R bounds the top. If it divides 2^a+1, cancellation along the path bounds the product of the odd parts of its edge multipliers together with the top's cofactor. In the latter case, descent gives equations of the form Dp = 2^j+C with bounded D and C. Periodicity of powers of two produces a block of exponents at which all the candidate prime labels would be composite. A bounded step cannot skip that whole block. This gives existence of N(K) without requiring a numerical search for the period.

## Which parents can have a long edge

The number of distinct long parents throughout the forest is at most

```text
(B − 1) + 4 + ∑_{z∈S} e(z) + ⌊(a − (47 + |Q| + |S|)) / 2⌋.
```

Natural-number subtraction is used. There are at most B−1 branching parents. Four fixed odd primes can supply one successor each. A repeated prime z can supply at most e(z) different successors. Every remaining long parent has a successor divisible by 8. The ten fixed successors already use 48 powers of two; after each member of Q and S gets its first power of two, every such parent needs two more. [Forest accounting](PrimeForestLongBudget.lean)

There is a consequence that uses the least-prime theorem directly. Take any set T of long parents along a path, each with one forest child and with successor indivisible by 8. If each repeated prime divides at most E of their successors, then |T| ≤ 4 + ((2 × 10¹³)B − 3)E. In particular, a path with more such parents must use some repeated prime at least E+1 times. [Multiplicity theorem](PrimeForestDeskCharges.lean)

The registered H2 still asks for a bound depending on B alone. The least-prime and cardinality bounds give no upper bound so far on the other prime labels, the exponents e(z), or the off-path product R. [Registered question](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H1.R1.H2)


## Reproducing the result

The [source bundle](Erdos1052DeskAdapter.zip) includes the earlier finite certificate, the new Lean sources, an environment setup script and a verifier. It pins Lean 4.33.1, Mathlib, Formal Conjectures and the nine upstream reductions. Its README gives the commands for rebuilding on a new machine or cloud runner after local caches have been cleared. The [verification receipt](Erdos1052DeskAdapter-verification.txt) records the exact source archive and the audit results.
