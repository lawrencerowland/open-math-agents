import PrimeForestRealSubset
import PrimeForestValuation
import PrimeForestClosureCertified
import PrimeForestDFSNoSubset

/-! A bound on the least repeated odd prime for every terminal count in the
19423 branch of Erdős 1052. The two product identities in Branch are the
prime-component identities for n and its unitary divisor sum. -/
namespace Erdos1052LeastRepeated
open PrimeForestBranchBalance PrimeForestQuotients PrimeForestPrefix
open FiniteForestCounting (terminals divisibilityEdge)

/-- For an arbitrary bound B on the number of terminals, at least one
odd prime with square dividing n is at most (2·10¹³)B. -/
theorem repeated_prime_of_terminal_count {n a B : Nat} {vs : List Nat} {terms : Terms}
    (b : Branch n a vs terms) (count : terminals vs divisibilityEdge≤B)
    (oddTerms : ∀ t∈terms,t.1%2=1) :
    ∃ z, PrimeLabel z ∧ z%2=1 ∧ z^2∣n ∧ z≤20000000000000*B := by
  exact PrimeForestRealSubset.bounded_witness b count oddTerms
    (PrimeForestClosureCertified.small_nodes b)
    (fun outside _ hp small _ listed dvd => PrimeForestClosureCertified.forced_child b outside hp small listed dvd)
    PrimeForestExactDFS.no_subset

/-- The least repeated odd prime in an actual branch lies in [25000,(2·10¹³)B].
The exact-valuation hypothesis uses divisibility alone. -/
theorem least_repeated_prime {n a B : Nat} {vs : List Nat} {terms : Terms}
    (b : Branch n a vs terms) (exactTwo : ¬ 2^(a+1)∣n)
    (count : terminals vs divisibilityEdge≤B) :
    ∃ z, PrimeLabel z ∧ z%2=1 ∧ z^2∣n ∧ 25000≤z ∧ z≤20000000000000*B ∧
      ∀ w, PrimeLabel w → w%2=1 → w^2∣n → z≤w := by
  obtain ⟨k,pk,ok,sk,hk⟩ := repeated_prime_of_terminal_count b count
    (PrimeForestValuation.odd_terms_of_exact_two_part b exactTwo)
  obtain ⟨z,⟨pz,oz,sz⟩,zk,least⟩ := PrimeForestRealSubset.least_from_witness
    (fun w => PrimeLabel w ∧ w%2=1 ∧ w^2∣n) (k:=k) ⟨pk,ok,sk⟩
  obtain ⟨e,he⟩ := b.repeated z pz (by omega) sz
  exact ⟨z,pz,oz,sz,(b.largeRepeated (z,e) he).1,Nat.le_trans zk hk,
    fun w pw ow sw => least w ⟨pw,ow,sw⟩⟩

/-- The branch condition that every member of the repeated-prime set is at
least its cardinality plus three also bounds that cardinality in terms of B. -/
theorem repeated_prime_count {n a B : Nat} {vs S : List Nat} {terms : Terms}
    (b : Branch n a vs terms) (exactTwo : ¬ 2^(a+1)∣n)
    (count : terminals vs divisibilityEdge≤B)
    (complete : ∀ z, PrimeLabel z → z%2=1 → z^2∣n → z∈S)
    (sizes : ∀ z∈S, S.length+3≤z) :
    S.length+3≤20000000000000*B := by
  obtain ⟨z,prime,odd,sq,_,bound,_⟩ := least_repeated_prime b exactTwo count
  exact Nat.le_trans (sizes z (complete z prime odd sq)) bound

end Erdos1052LeastRepeated

#print axioms Erdos1052LeastRepeated.least_repeated_prime
#print axioms Erdos1052LeastRepeated.repeated_prime_count
