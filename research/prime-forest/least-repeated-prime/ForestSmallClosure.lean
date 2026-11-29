import ForestBranchBalance

/-! Why a prime below a cutoff with no repeated odd primes below it can be
generated using only the four remaining small simple labels and other
smaller vertices of the same forest. -/
namespace PrimeForestSmallClosure
open PrimeForestBranchBalance PrimeForestQuotients
open Erdos1052TwoTerminals (smallPrimes)
open Erdos1052Chain (numerator denominator)

private theorem product_prime {p a b : Nat} (prime : PrimeLabel p) (divides : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  rcases prime.2 (p.gcd a) (Nat.gcd_dvd_left p a) with one|all
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left one divides)
  · exact Or.inl (all ▸ Nat.gcd_dvd_right p a)

private theorem power_prime {p a e : Nat} (prime : PrimeLabel p) (divides : p ∣ a^e) : p ∣ a := by
  induction e with
  | zero =>
    have one : p ∣ 1 := by simpa using divides
    have := Nat.le_of_dvd (by decide : 0<1) one
    have := prime.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at divides
    rcases product_prime prime divides with rest|hit
    · exact ih rest
    · exact hit

private theorem prime_list {xs : List Nat} {p : Nat} (prime : PrimeLabel p) (divides : p ∣ xs.prod) :
    ∃ x ∈ xs, p ∣ x := by
  induction xs with
  | nil =>
    have := prime.1
    have := Nat.le_of_dvd (by decide : 0<1) divides
    omega
  | cons x xs ih =>
    rcases product_prime prime divides with left|right
    · exact ⟨x,List.mem_cons_self,left⟩
    · obtain ⟨y,mem,d⟩ := ih right
      exact ⟨y,List.mem_cons_of_mem _ mem,d⟩

private theorem member_product {x : Nat} {xs : List Nat} (member : x ∈ xs) : x ∣ xs.prod := by
  rw [(List.perm_cons_erase member).prod_nat, List.prod_cons]
  exact Nat.dvd_mul_right ..

private theorem small_prime_hi {v : Nat} (m : v∈smallPrimes) : 0<v ∧ v≤19423 := by
  simp [smallPrimes] at m
  omega

/-- A large simple odd divisor of n occurs in the vertex list. This follows
from the denominator product even when the repeated-component list has
only been specified by its positive exponents and supply conditions. -/
theorem large_simple_in_forest {n a : Nat} {vs : List Nat} {terms : Terms} (b : Branch n a vs terms)
    {p : Nat} (prime : PrimeLabel p) (high : 19423<p) (divides : p∣n) (simple : ¬p^2∣n) : p∈vs := by
  rw [b.den] at divides
  rcases product_prime prime divides with left|right
  · rcases product_prime prime left with early|rep
    · rcases product_prime prime early with two|sm
      · have := Nat.le_of_dvd (by decide : 0<2) (power_prime prime two)
        omega
      · obtain ⟨v,hv,pv⟩ := prime_list prime sm
        obtain ⟨vpos,vmax⟩ := small_prime_hi hv
        have := Nat.le_of_dvd vpos pv
        omega
    · obtain ⟨v,hv,pv⟩ := prime_list prime rep
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hv
      have base := power_prime prime pv
      have minimum := (b.largeRepeated t mem).2
      have sqBase : p^2 ∣ t.1^2 := by simpa only [Nat.pow_two] using Nat.mul_dvd_mul base base
      have sqPow := Nat.pow_dvd_pow t.1 minimum
      have powIn := member_product (List.mem_map.mpr ⟨t,mem,rfl⟩ :
        t.1^t.2 ∈ terms.map (fun t => t.1^t.2))
      have inN : t.1^t.2 ∣ n := by
        rw [b.den]
        exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd powIn _) _
      exact (simple (Nat.dvd_trans sqBase (Nat.dvd_trans sqPow inN))).elim
  · obtain ⟨q,mem,pq⟩ := prime_list prime right
    rcases (b.primes q mem).2 p pq with one|eq
    · omega
    · exact eq ▸ mem

private theorem successor_dvd {n a : Nat} {vs : List Nat} {terms : Terms} (b : Branch n a vs terms)
    {q : Nat} (member : q∈vs) : q+1 ∣ 2*n := by
  have d := member_product (List.mem_map.mpr ⟨q,member,rfl⟩ : q+1 ∈ vs.map (·+1))
  rw [b.num]
  exact Nat.dvd_mul_left_of_dvd d _

/-- Every odd prime factor of a vertex successor is one of four unspent
small labels, a child in the same forest, or a listed repeated prime. -/
theorem successor_source {n a : Nat} {vs : List Nat} {terms : Terms} (b : Branch n a vs terms)
    {q p : Nat} (member : q∈vs) (prime : PrimeLabel p) (odd : p%2=1) (divides : p∣q+1) :
    Unspent p ∨ p∈vs ∨ ∃ e, (p,e)∈terms := by
  rcases divisor_class b.supplies member prime odd divides with fixed|large
  · exact Or.inl fixed
  · have pn := odd_dvd_of_dvd_twice odd (Nat.dvd_trans divides (successor_dvd b member))
    by_cases repeated : p^2 ∣ n
    · exact Or.inr (Or.inr (b.repeated p prime (by omega) repeated))
    · exact Or.inr (Or.inl (large_simple_in_forest b prime (by omega) pn repeated))

/-- Under the absence of repeated primes up to X, a successor of a vertex
below X can use only the four unspent simple labels and strictly smaller
vertices. Each of these odd factors occurs only once in that successor. -/
theorem below_cutoff_sources {n a X : Nat} {vs : List Nat} {terms : Terms} (b : Branch n a vs terms)
    (outside : ∀ z, PrimeLabel z → z%2=1 → z^2∣n → X<z)
    {q p : Nat} (member : q∈vs) (small : q<X) (prime : PrimeLabel p) (odd : p%2=1)
    (divides : p ∣ q+1) : (Unspent p ∨ p∈vs ∧ p<q) ∧ ¬p^2∣q+1 := by
  have pLe := Nat.le_of_dvd (show 0<q+1 by omega) divides
  have high : ¬p^2∣n := fun rep => by have := outside p prime odd rep; omega
  constructor
  · rcases divisor_class b.supplies member prime odd divides with fixed|large
    · exact Or.inl fixed
    · have pn := odd_dvd_of_dvd_twice odd (Nat.dvd_trans divides (successor_dvd b member))
      have pv := large_simple_in_forest b prime (by omega) pn high
      have oddq := (b.oddSimple q (List.mem_append_right _ member)).1
      exact Or.inr ⟨pv,FiniteForestCounting.divisibilityEdge_decreases (by have := b.floor q member; omega)
        oddq odd (decide_eq_true divides)⟩
  · intro square
    have ss : p^2%2=1 := by simp [Nat.pow_two,Nat.mul_mod,odd]
    exact high (odd_dvd_of_dvd_twice ss (Nat.dvd_trans square (successor_dvd b member)))
end PrimeForestSmallClosure
