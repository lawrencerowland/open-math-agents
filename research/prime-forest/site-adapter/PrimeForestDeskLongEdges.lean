import PrimeForestDeskBound
import PrimeForestLongBudget
import PrimeForestOutsideHorizon

namespace PrimeForestSite
open PrimeForestMathlibFactors PrimeForestPathCover PrimeForestMixedPath
open FiniteForestCounting (divisibilityEdge)

theorem desk_long_budget (B : ℕ) : underH2 B (fun n S Q =>
    (longParents Q).card ≤ (B-1)+4+(∑z∈S,n.factorization z) +
      (padicValNat 2 n - (47+Q.card+S.card))/2) := by
  apply from_components
  intro n S Q hn b _ hS _ hmin count
  have exactTwo : ¬2^(padicValNat 2 n+1)∣n := by
    intro dvd
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp dvd
    rw [Nat.factorization_def n Nat.prime_two] at h
    omega
  exact total_long_budget hn b exactTwo hS ((terminals_eq Q) ▸ count) hmin

/-- All paths whose off-path odd component product is bounded have a uniform
length bound, simultaneously across every instance of the desk question. -/
theorem desk_path_length (K : ℕ) : ∃ N : ℕ, ∀ B, underH2 B (fun n S Q =>
    ∀ (P : Path) (others : List ℕ), P.valid divisibilityEdge →
      (P.vertices++others).Perm Q.toList → (outside (repeatedTerms n S) others).prod ≤ K →
      P.rest.length ≤ N) := by
  obtain ⟨N,all⟩ := uniform_length_from_outside K
  refine ⟨N,fun B => from_components B _ ?_⟩
  intro n S Q _ b _ _ _ _ _ P others valid part cost
  exact all b P others valid part cost

/-- The path endpoint ratio limits the count even without an outside-product bound. -/
theorem desk_path_edges (B : ℕ) : underH2 B (fun _ _ Q =>
    ∀ (P : Path), P.valid divisibilityEdge → (∀q∈P.vertices,q∈Q) →
      P.rest.length + 2*longEdges P.top P.rest ≤ ((P.top-1)/(P.terminal-1)).log2) := by
  apply from_components
  intro n S Q _ b _ _ _ _ _ P valid inside
  exact actual_log_bound b P valid (fun q hq => Finset.mem_toList.mpr (inside q hq))

end PrimeForestSite
#print axioms PrimeForestSite.desk_long_budget
#print axioms PrimeForestSite.desk_path_length
#print axioms PrimeForestSite.desk_path_edges
