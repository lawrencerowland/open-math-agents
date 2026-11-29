import PrimeForestDeskBound
import PrimeForestChargeMultiplicity

namespace PrimeForestSite
open PrimeForestMathlibFactors PrimeForestBinaryBudget

/-- This applies to any selection T, including parents along a single path.
Only parents with a unique forest child and a successor not divisible by eight
enter T. A large T forces one repeated prime to supply many distinct successors. -/
theorem desk_charge_multiplicity (B E : ℕ) : underH2 B (fun _ S Q =>
    ∀ T⊆Q, (∀p∈T, (∃r∈Q, r∣p+1 ∧ 4*r≤p+1) ∧ degree Q p<2 ∧ heavy p=false) →
    (∀z∈S,(T.filter (fun p => z∣p+1)).card≤E) →
    T.card≤4+(20000000000000*B-3)*E) := by
  apply from_components
  intro n S Q hn b eq hS hadm _ count T sub selected cap
  subst Q
  have card := (least_mem_finset (n:=n) (B:=B) (S:=S) hn b hS hadm count).2
  have le := Nat.mul_le_mul_right E (show S.card≤20000000000000*B-3 by omega)
  exact (charge_multiplicity b sub selected cap).trans (Nat.add_le_add_left le 4)

end PrimeForestSite
#print axioms PrimeForestSite.desk_charge_multiplicity
