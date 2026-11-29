import PrimeForestActualBranch
import PrimeForestMathlibFactors

/-! The premises of `underH2` are the binders of the registered H2,
including its own finite sets of simple primes, extra primes and terminals. -/
set_option maxHeartbeats 1200000

namespace PrimeForestSite
open PrimeForestMathlibFactors Erdos1052TwoTerminals
open scoped BigOperators

def underH2 (B : ℕ) (goal : ℕ → Finset ℕ → Finset ℕ → Prop) : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    terminals.card ≤ B →
    goal n S Q

def leastFacts (B : ℕ) (S : Finset ℕ) : Prop :=
  (∃ z∈S, 25000≤z ∧ z≤20000000000000*B ∧ ∀w∈S,z≤w) ∧ S.card+3≤20000000000000*B

def longBound (C : ℕ) (Q : Finset ℕ) : Prop :=
  (Q.filter (fun q => ∃ r∈Q, r∣q+1 ∧ 4*r≤q+1)).card ≤ C

/-- Translate a theorem of the branch with its canonical factor data back to
the exact finite sets and terminal-count assumption of the registered question. -/
theorem from_components (B : ℕ) (goal : ℕ → Finset ℕ → Finset ℕ → Prop)
    (prove : ∀ (n : ℕ) (S Q : Finset ℕ), n≠0 →
      PrimeForestBranchBalance.Branch n (padicValNat 2 n) Q.toList (repeatedTerms n S) →
      Q=extraSet n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
      (∀z∈S,S.card+3≤z) → (∀z∈S,25000≤z) →
      (Q.filter (fun q => ∀r∈Q, ¬r∣q+1)).card≤B → goal n S Q) : underH2 B goal := by
  intro n hu _hns S hS hadm _hp _h4 h3 h5 h7 h19 _hres _h16 _h64 h31 h223 h607 h3967 h48 hthin hmin h8191 _h7933 _h16381 h19423 hsmall extra hfloor P Q terms hcount
  have fixedDiv (p : ℕ) (hp : p∈smallPrimes) : p∣n := by
    simp only [smallPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h3,h5,h7,h19,h31,h223,h607,h3967,h8191,h19423]
  have classify (p : ℕ) (pr : p.Prime) (dvd : p∣n) (sq : ¬p^2∣n) (low : p<41348) :
      p=2 ∨ p∈smallPrimes := by
    simpa only [smallPrimes,List.mem_cons,List.not_mem_nil,or_false] using hsmall p pr dvd sq low
  have h2 : 2∣n := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans h48)
  obtain ⟨den,num⟩ := factor_lists (n:=n) (S:=S) hu h2 hS hmin fixedDiv classify
  have branch := actual_branch (n:=n) (S:=S) hu.2.ne' hS h48 hthin hmin fixedDiv classify hfloor den num
  exact prove n S Q hu.2.ne' branch rfl hS (fun z hz => (hadm z hz).2) hmin hcount

/-- The least-prime bound specialized to the registered finite-set hypotheses. -/
theorem desk_least (B : ℕ) : underH2 B (fun _ S _ => leastFacts B S) :=
  from_components B _ (fun n S Q hn b eq hS hadm _ count => by
    subst Q
    exact least_mem_finset (n:=n) (B:=B) (S:=S) hn b hS hadm count)

theorem combine {B : ℕ} {P R : ℕ → Finset ℕ → Finset ℕ → Prop}
    (p : underH2 B P) (pr : underH2 B (fun n S Q => P n S Q → R n S Q)) :
    underH2 B R := by
  intro n hu _hns S hS hadm _hp _h4 h3 h5 h7 h19 _hres _h16 _h64 h31 h223 h607 h3967 h48 hthin hmin h8191 _h7933 _h16381 h19423 hsmall extra hfloor P Q terms hcount
  exact (pr n hu _hns S hS hadm _hp _h4 h3 h5 h7 h19 _hres _h16 _h64 h31 h223 h607 h3967 h48
    hthin hmin h8191 _h7933 _h16381 h19423 hsmall hfloor hcount)
    (p n hu _hns S hS hadm _hp _h4 h3 h5 h7 h19 _hres _h16 _h64 h31 h223 h607 h3967 h48
    hthin hmin h8191 _h7933 _h16381 h19423 hsmall hfloor hcount)

def restrictedH2 : Prop := ∀ B, ∃ C, underH2 B (fun _ S Q => leastFacts B S → longBound C Q)

end PrimeForestSite
