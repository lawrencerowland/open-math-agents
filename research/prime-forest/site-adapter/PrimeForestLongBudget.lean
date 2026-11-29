import PrimeForestMixedParent
import PrimeForestFreshCharges

namespace PrimeForestSite
open PrimeForestBranchBalance PrimeForestQuotients PrimeForestMathlibFactors
open Erdos1052TwoTerminals PrimeForestBinaryBudget
open FiniteForestCounting (divisibilityEdge)

def longParents (Q : Finset ℕ) : Finset ℕ :=
  Q.filter (fun p => ∃ r ∈ Q, r ∣ p+1 ∧ 4*r≤p+1)

/-- The estimate counts every long parent. It depends on the excess binary
valuation and the repeated-prime exponents, as well as on the terminal budget. -/
theorem total_long_budget {n a B : ℕ} {S Q : Finset ℕ}
    (hn : n≠0) (b : Branch n a Q.toList (repeatedTerms n S))
    (exactTwo : ¬2^(a+1)∣n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (count : FiniteForestCounting.terminals Q.toList divisibilityEdge≤B)
    (hmin : ∀z∈S,25000≤z) :
    (longParents Q).card ≤ (B-1) + 4 + (∑z∈S,n.factorization z) +
      (a - (47+Q.card+S.card))/2 := by
  classical
  let forks := Q.filter (fun p => 2≤degree Q p)
  let binary := Q.filter (fun p => heavy p=true)
  let charged := Q.filter (fun p => ∃z∈fresh∪S, z∣p+1)
  have sub : longParents Q ⊆ (forks ∪ binary) ∪ charged := by
    intro p h
    obtain ⟨hp,hpLong⟩ := Finset.mem_filter.mp h
    rcases classify_long b hp hpLong with fork|power|debt
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,fork⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,power⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,debt⟩)
  have sumCard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have twoCard := Finset.card_union_le forks binary
  have hasTwo := two_terminals_of_integer_products Q.toList _ b.nodup
    (fun p hp => b.oddSimple p (List.mem_append_right _ hp)) b.floor b.largeExponent
    b.largeRepeated b.budget b.den b.num
  have nonempty : Q.toList ≠ [] := by
    intro h
    rw [h] at hasTwo
    contradiction
  have simple (p : ℕ) (h : p∈Q.toList) := b.oddSimple p (List.mem_append_right _ h)
  have supply := (Erdos1052Budget.normalized_abundancy a n smallPrimes _ Q.toList b.den b.num).2
  have forkBound := FiniteForestCounting.branching_lt_terminals_of_decreasing_rank Q.toList b.nodup
    nonempty divisibilityEdge (FiniteForestCounting.unique_parent_of_squarefree_labels _ supply simple)
    id (fun p hp c hc h => by
      change c<p
      exact FiniteForestCounting.divisibilityEdge_decreases
        (by have := b.floor p hp; omega) (simple _ hp).1 (simple _ hc).1 h)
  have forkEq : FiniteForestCounting.branching Q.toList divisibilityEdge = forks.card := by
    unfold FiniteForestCounting.branching
    simpa only [list_degree,decide_eq_true_eq,forks] using
      count_toList Q (fun p=>decide (2≤FiniteForestCounting.outdegree Q.toList divisibilityEdge p))
  rw [forkEq] at forkBound
  have binaryBound := forest_budget b exactTwo
  rw [count_toList Q heavy] at binaryBound
  simp only [repeatedTerms,List.length_map,Finset.length_toList] at binaryBound
  change 47+Q.card+S.card+2*binary.card≤a at binaryBound
  have chargeBound := PrimeForestRepeatedCharges.card_le_four_add_sum_factorization hn Q S charged
    hS hmin (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2) (product_supply b)
  omega

end PrimeForestSite
