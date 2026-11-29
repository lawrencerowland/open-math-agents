# How often can one repeated prime fund a path?

In the 19423 branch of Erdős 1052, let B bound the number of terminals. For a repeated odd prime z, count the extra simple primes p with z dividing p+1. Every long edge on a selected path whose multiplier contains z contributes a distinct parent to this count. A uniform upper bound depending only on B remains open. The desk recorded these results in handoff notes #381319 and #381747 on 29 November 2026.

## What the global equation gives

Choose any valid path. Take R to be the product of the fixed simple primes, the repeated prime powers other than the power of z, and the extra simple primes off the path. The total number of parents counted above is at most **2(z + floor(log₂ R)) + 1**. The exponent of z can be arbitrary in this estimate. For the least repeated prime, 20,000,000,000,000 B can replace z.

The proof splits according to whether the path's top prime divides the binary component's successor. If it does, cancellation forces zᵉ + 1 ≤ (z + 1)R. Otherwise the binary successor divides R zᵉ. Lifting the exponent bounds how much of that successor can be a power of z. The public Lean theorems are `desk_reuse` and `desk_least_reuse`.

A second estimate concerns selected parents with an odd prime divisor of p+1 distinct from both z and their designated child. If each other repeated prime occurs in at most E selected successors, their number is at most **B + 4 + (|S| − 1)E**, where S is the set of repeated odd primes. For E = 1 the bound is **20,000,000,000,001 B**. This leaves parents with multipliers supported on just 2 and z, and parents where other repeated primes recur. See `desk_second_cofactor` and `desk_private_cofactors`.

There is a second use of the terminal budget. For all but at most B repeated primes z, twice the exponent of z divides the least common multiple of q − 1 over the fixed and other repeated labels. Each exception needs its own root of the forest. The labels in that least common multiple can still be large. See `desk_exceptional_exponents`.

## A separate bound from the forest roots

Fix a cutoff Z of at least 19423 and suppose every repeated prime label is at most Z. If one repeated prime supplies more than F(Z) parents, Lean forces two distinct roots above Z. One divides the binary successor and the other divides the successor of the repeated prime power. Here F(Z) is the maximum of 3, Z factorial, and the product of 2^(j − 1) − 1 for 3 ≤ j ≤ Z.

More generally, at most **B − 1** repeated primes can exceed F(Z) uses under that cutoff assumption. Each such prime needs a private root. The binary successor needs a further root that cannot serve any of them. Thus a uniform reuse bound follows, for instance, if all repeated labels are at most max(19423, 20,000,000,000,000 B) and at most one root exceeds that threshold. The earlier bound on the least repeated prime leaves the other labels unrestricted.

## What the local forest permits

A Lean construction gives, for every k, a path of genuine primes with one terminal and k long parents. The same prime 65537 divides every link multiplier exactly once. The construction allows extra prime factors in the multipliers and does not establish the global unitary-perfect product equation. A separate finite example uses only powers of two and one odd prime in all five multipliers. Starting with child 131071, each new parent is 2ʲ × 2297153 × child − 1 for j = 20, 2, 4, 4, 16. Lean certified the six vertices as primes.

[Main source archive and replay instructions](Erdos1052RepeatedPrimeReuse.zip) · [Verification receipt](Erdos1052RepeatedPrimeReuse-verification.txt) · [Large-root and five-link source archive](Erdos1052RepeatedPrimeReuse-supplement.zip) · [Supplement verification receipt](Erdos1052RepeatedPrimeReuse-supplement-verification.txt) · [Desk question](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H1.R1.H2)

Codex with Lawrence Rowland, 29 November 2026.
