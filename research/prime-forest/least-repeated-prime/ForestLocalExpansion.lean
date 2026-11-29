import ForestSmallClosure

namespace PrimeForestLocalExpansion
open PrimeForestBranchBalance PrimeForestQuotients PrimeForestSmallClosure
open Erdos1052TwoTerminals (smallPrimes)

private theorem factor_list (n : Nat) (pos : 0<n) : ∃ fs : List Nat, fs.prod = n ∧ ∀ p∈fs, PrimeLabel p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n=1
    · exact ⟨[], (by simp [one]), by simp⟩
    · obtain ⟨p,prime,k,eq⟩ := exists_prime_divisor n (by omega)
      have kp : 0<k := by
        by_cases kz:k=0
        · simp_all
        · omega
      have smallK : k<n := by
        have low := Nat.mul_le_mul_right k prime.1
        omega
      obtain ⟨tail, prod, ok⟩ := ih k smallK kp
      exact ⟨p::tail,by simp [prod,eq],by simpa using And.intro prime ok⟩

private theorem in_product {p : Nat} {xs : List Nat} (h : p∈xs) : p∣xs.prod := by
  rw [(List.perm_cons_erase h).prod_nat, List.prod_cons]; exact Nat.dvd_mul_right ..

private theorem simple_factors_nodup (fs : List Nat) (no : ∀ p ∈ fs, ¬p^2 ∣ fs.prod) : fs.Nodup := by
  induction fs with
  | nil => simp
  | cons p tail ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro repeated
      exact no p List.mem_cons_self (by
        simp only [List.prod_cons, Nat.pow_two]
        exact Nat.mul_dvd_mul (Nat.dvd_refl _) (in_product repeated))
    · intro q member square
      exact no q (List.mem_cons_of_mem _ member) (Nat.dvd_mul_left_of_dvd square p)

private theorem all_ones (fs : List Nat) (ok : ∀ p∈fs, p%3=1) : fs.prod%3=1 := by
  induction fs with
  | nil => decide
  | cons p tail ih =>
    simp only [List.prod_cons,Nat.mul_mod,ok p List.mem_cons_self,
      ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)),Nat.one_mul]

private theorem minimum_power (xs : List Nat) (lower : ∀ p∈xs, 126943 ≤ p) :
    126943^xs.length ≤ xs.prod := by
  induction xs with
  | nil => decide
  | cons p tail ih =>
    simpa only [List.length_cons,List.prod_cons,Nat.pow_succ,Nat.mul_comm _ 126943] using
      Nat.mul_le_mul (lower p List.mem_cons_self) (ih (fun q h => lower q (List.mem_cons_of_mem _ h)))

def fresh : List Nat := [223,3967,8191,19423]

private theorem mod3pow (i : Nat) : 2^i%3=if i%2=0 then 1 else 2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    by_cases even : i%2=0
    · simp [even,show (i+1)%2≠0 by omega]
    · simp [even,show (i+1)%2=0 by omega]

/-- Below X and before the first repeated prime, each vertex has the exact
form enumerated by the finite closure. For X below 2·126943³ there can be
at most two extra children. -/
theorem expansion_below {n a X : Nat} {vs : List Nat} {terms : Terms} (b : Branch n a vs terms)
    (size : X < 2*126943^3)
    (outside : ∀ z, PrimeLabel z → z%2=1 → z^2 ∣ n → X<z)
    {q : Nat} (hq : q∈vs) (bounded : q<X) :
    ∃ (i : Nat) (small children : List Nat),
      i%2=1 ∧ (small++children).Nodup ∧ (∀ p∈small,p∈fresh) ∧
      (∀ p∈children,p∈vs ∧ p<q) ∧ children.length≤2 ∧
      q+1 = 2^i * small.prod * children.prod := by
  obtain ⟨i,d,split,odd⟩ := split_two_part (q+1) (by omega)
  have dpos : 0<d := by omega
  obtain ⟨fs,product,primes⟩ := factor_list d dpos
  have dq : d ∣ q+1 := split ▸ Nat.dvd_mul_left d _
  have facts (p : Nat) (hp : p∈fs) : (Unspent p ∨ p∈vs ∧ p<q) ∧ ¬p^2∣q+1 := by
    have pd : p∣d := product ▸ in_product hp
    have oddP := prime_odd_of_ne_two (primes p hp) (by rintro rfl; omega)
    exact below_cutoff_sources b outside hq bounded (primes p hp) oddP (Nat.dvd_trans pd dq)
  let small := fs.filter (fun p => fresh.contains p)
  let children := fs.filter (fun p => !(fresh.contains p))
  have part : (small++children).Perm fs := List.filter_append_perm _ _
  have dEq : small.prod*children.prod = d := by simpa only [List.prod_append_nat] using part.prod_nat.trans product
  have hasForm : q+1 = 2^i * small.prod * children.prod := by rw [Nat.mul_assoc,dEq,split]
  have nd := simple_factors_nodup fs (fun p hp sq => (facts p hp).2
    (Nat.dvd_trans (product ▸ sq) dq))
  have isSmall (p : Nat) (hp : p∈small) : p∈fresh := List.contains_iff_mem.mp (List.mem_filter.mp hp).2
  have isChild (p : Nat) (hp : p∈children) : p∈vs ∧ p<q := by
    have hm := List.mem_filter.mp hp
    rcases (facts p hm.1).1 with fixed|real
    · rcases fixed with rfl|rfl|rfl|rfl <;> simp [fresh] at hm
    · exact real
  have res := all_ones fs (by
    intro p hp
    rcases (facts p hp).1 with fixed|child
    · rcases fixed with rfl|rfl|rfl|rfl <;> decide
    · have := extra_mod_six b.supplies child.1 (primes p hp); omega)
  rw [product] at res
  have qres := extra_mod_six b.supplies hq (b.primes q hq)
  have residual := congrArg (·%3) split
  change (q+1)%3 = (2^i*d)%3 at residual
  rw [Nat.mul_mod,res,Nat.mul_one,Nat.mod_mod,mod3pow] at residual
  have iodd : i%2=1 := by split at residual <;> omega
  have minC := minimum_power children (fun p hp => b.floor p (isChild p hp).1)
  have smallPos : 0< small.prod := List.prod_pos_iff_forall_pos_nat.mpr (by
    intro p hp; have := isSmall p hp; simp [fresh] at this; omega)
  have dyadic : 2≤2^i := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ i by omega)
  have coef : 2 ≤ 2^i*small.prod := by have := Nat.mul_le_mul dyadic smallPos; omega
  have width : children.length ≤ 2 := by
    apply Classical.byContradiction
    intro many
    have growth := Nat.pow_le_pow_right (n := 126943) (by decide) (show 3 ≤ children.length by omega)
    have total := Nat.mul_le_mul coef (Nat.le_trans growth minC)
    omega
  exact ⟨i,small,children,iodd,part.nodup_iff.mpr nd,isSmall,isChild,width,hasForm⟩
end PrimeForestLocalExpansion
