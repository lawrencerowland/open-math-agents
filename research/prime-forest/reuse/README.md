# How often can one repeated prime fund a path?

In the 19423 branch of Erdős 1052, let B bound the number of terminals. For a repeated odd prime z, count the extra simple primes p with z dividing p+1. Every long edge on a selected path whose multiplier contains z contributes a distinct parent to this count. A uniform upper bound depending only on B remains open.

## What the global equation gives

Choose any valid path. Take R to be the product of the fixed simple primes, the repeated prime powers other than the power of z, and the extra simple primes off the path. The total number of parents counted above is at most **2(z + floor(log₂ R)) + 1**. The exponent of z can be arbitrary in this estimate. For the least repeated prime, 20,000,000,000,000 B can replace z.

The proof splits according to whether the path's top prime divides the binary component's successor. If it does, cancellation forces zᵉ + 1 ≤ (z + 1)R. Otherwise the binary successor divides R zᵉ. Lifting the exponent bounds how much of that successor can be a power of z. The public Lean theorems are `desk_reuse` and `desk_least_reuse`.

A second estimate concerns selected parents with an odd prime divisor of p+1 distinct from both z and their designated child. If each other repeated prime occurs in at most E selected successors, their number is at most **B + 4 + (|S| − 1)E**, where S is the set of repeated odd primes. For E = 1 the bound is **20,000,000,000,001 B**. This leaves parents with multipliers supported on just 2 and z, and parents where other repeated primes recur. See `desk_second_cofactor` and `desk_private_cofactors`.

There is a second use of the terminal budget. For all but at most B repeated primes z, twice the exponent of z divides the least common multiple of q − 1 over the fixed and other repeated labels. Each exception needs its own root of the forest. The labels in that least common multiple can still be large. See `desk_exceptional_exponents`.

## What the local forest permits

A Lean construction gives, for every k, a path of genuine primes with one terminal and k long parents. The same prime 65537 divides every link multiplier exactly once. The construction allows extra prime factors in the multipliers and does not establish the global unitary-perfect product equation.

[Source archive and replay instructions](Erdos1052RepeatedPrimeReuse.zip) · [Verification receipt](Erdos1052RepeatedPrimeReuse-verification.txt) · [Desk question](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H1.R1.H2)
