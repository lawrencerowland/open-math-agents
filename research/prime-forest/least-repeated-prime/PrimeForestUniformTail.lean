import Erdos1052PrimeForest

namespace Erdos1052UniformTail
open Erdos1052Budget

private theorem inv_nonneg {x : Rat} (hx : 0 < x) : 0 ≤ 1/x := by
  rw [Rat.div_def,Rat.one_mul]
  exact Rat.le_of_lt (Rat.inv_pos.mpr hx)

private theorem reciprocal_order {a b : Rat} (bp : 0 < b) (h : b ≤ a) : 1/a ≤ 1/b := by
  have ap : 0 < a := by grind
  apply Rat.le_of_mul_le_mul_right (c:=a*b) _ (Rat.mul_pos ap bp)
  rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt ap),Rat.one_mul,
      Rat.mul_comm a b,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt bp),Rat.one_mul]
  exact h

private theorem scaled_recip (Z z : Rat) : 1/(Z*z) = 1/(5*Z)*(5/z) := by
  simp only [Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
  rw [Rat.mul_assoc Z⁻¹,← Rat.mul_assoc (5:Rat)⁻¹,Rat.inv_mul_cancel _ (by decide),
      Rat.one_mul,Rat.mul_comm z⁻¹]

/-- The given spending budget, applied above any floor Z, limits the repeated
prime contribution to one plus 1/(25000 Z). -/
theorem repeated_product_under_floor (terms : List (Nat × Nat)) (Z : Nat) (pos : 0 < Z)
    (floor : ∀ t∈terms, Z ≤ t.1 ∧ 2 ≤ t.2)
    (budget : (terms.map (fun t => 1 + 5/(t.1 : Rat))).prod ≤ 5001/5000) :
    Erdos1052TwoTerminals.repeatedProduct terms ≤ 1 + 1/(25000*(Z:Rat)) := by
  let x (t : Nat × Nat) : Rat := 5/(t.1:Rat)
  let y (t : Nat × Nat) : Rat := 1/((t.1^t.2 : Nat):Rat)
  have zpos := Rat.natCast_pos.mpr pos
  have fiveZ := Rat.mul_pos (by decide : (0:Rat) < 5) zpos
  have c0 := inv_nonneg fiveZ
  have onele : (1:Rat) ≤ 5*(Z:Rat) := by
    have h := Rat.natCast_le_natCast.mpr (show 1 ≤ 5*Z by omega)
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using h
  have c1 : 1/(5*(Z:Rat)) ≤ 1 := by
    exact Rat.le_trans (reciprocal_order (by decide : (0:Rat) < 1) onele) (by decide +kernel)
  have xe : 1 + excess (terms.map x) ≤ 5001/5000 := by
    simpa only [one_add_excess,List.map_map,Function.comp_def,x] using budget
  have eqX : (5001/5000:Rat)=1+1/5000 := by decide +kernel
  rw [eqX] at xe
  have xc : excess (terms.map x) ≤ 1/5000 := Rat.add_le_add_left.mp xe
  have ye := excess_dilution terms x y (1/(5*(Z:Rat))) c1 (by
    intro t ht
    obtain ⟨large,exponent⟩ := floor t ht
    have qpos : 0 < t.1 := by omega
    have lo : Z*t.1 ≤ t.1^t.2 := Nat.le_trans (Nat.mul_le_mul_right t.1 large)
      (by simpa [Nat.pow_succ] using Nat.pow_le_pow_right qpos exponent)
    have rlo := Rat.natCast_le_natCast.mpr lo
    rw [Rat.natCast_mul] at rlo
    have qz := Rat.mul_pos zpos (Rat.natCast_pos.mpr qpos)
    have h := reciprocal_order qz rlo
    rw [scaled_recip] at h
    refine ⟨?_,inv_nonneg (Rat.natCast_pos.mpr (Nat.pow_pos qpos)),h⟩
    change 0 ≤ 5/(t.1:Rat)
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr qpos))))
  have total := Rat.le_trans ye (Rat.mul_le_mul_of_nonneg_left xc c0)
  have id : (1/(5*(Z:Rat)))*(1/5000) = 1/(25000*(Z:Rat)) := by
    simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev,Rat.mul_assoc]
    have k : (5:Rat)⁻¹*5000⁻¹=25000⁻¹ := by decide +kernel
    rw [k]
  rw [id] at total
  simpa only [Erdos1052TwoTerminals.repeatedProduct,one_add_excess,List.map_map,Function.comp_def,y] using
    (Rat.add_le_add_left (c:=1)).mpr total

/-- Combined complete-path and repeated-factor allowance for X = 2·10^13. -/
theorem numerical_allowance :
    let X : Rat := 20000000000000
    let omitted := 1/X + 8/(X-1) + 8/(3*(X-1))
    (1 + 1/(25000*X))/(1-omitted) < 1+20/X := by decide +kernel

end Erdos1052UniformTail

namespace Erdos1052UniformTail
open Erdos1052TerminalFloor (increment)

local instance : Std.Associative (fun (x y : Rat) => x*y) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (fun (x y : Rat) => x*y) := ⟨Rat.mul_comm⟩

/-- A gap of two between exponents shrinks the Mersenne terminal's increment
by at least a factor of four. -/
theorem mersenne_increment_quarter {i j : Nat} (large : 2 ≤ i) (gap : i+2 ≤ j) :
    4*increment (2^j-1) ≤ increment (2^i-1) := by
  have hi : 4 ≤ 2^i := Nat.pow_le_pow_right (n:=2) (by decide) large
  have hp : 2^i*4 ≤ 2^j := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) gap
    simpa only [Nat.pow_add] using this
  let a := (2^i-1)-1
  let b := (2^j-1)-1
  have h : 4*a ≤ b := by simp only [a,b]; omega
  have cast := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at cast
  have ap : 0 < (a : Rat) := Rat.natCast_pos.mpr (by simp only [a]; omega)
  have r := reciprocal_order (Rat.mul_pos (by decide : (0:Rat)<4) ap) cast
  have cmp := Rat.mul_le_mul_of_nonneg_left r (by decide : (0:Rat)≤8)
  change 4*(2/(b:Rat)) ≤ 2/(a:Rat)
  simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev] at cmp ⊢
  have eq₁ : (4:Rat)*2=8 := by decide +kernel
  have eq₂ : (8:Rat)*4⁻¹=2 := by decide +kernel
  rw [← Rat.mul_assoc,eq₁]
  rw [Rat.mul_comm (a:Rat)⁻¹,←Rat.mul_assoc,eq₂] at cmp
  exact cmp

private theorem quarter_sum (v : Rat) (tail : List Rat) (nonneg : ∀ y∈v::tail, 0 ≤ y)
    (sp : (v::tail).Pairwise (fun a b => 4*b ≤ a)) :
    (v::tail).sum ≤ (4/3)*v := by
  induction tail generalizing v with
  | nil =>
    simp only [List.sum_cons,List.sum_nil,Rat.add_zero]
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right
      (by decide +kernel : (1:Rat) ≤ 4/3) (nonneg v List.mem_cons_self)
  | cons u tail ih =>
    have htail := ih u (fun w hw => nonneg w (List.mem_cons_of_mem v hw)) sp.tail
    have hgap := List.rel_of_pairwise_cons sp List.mem_cons_self
    have scaled := Rat.mul_le_mul_of_nonneg_left hgap (by decide +kernel : (0:Rat) ≤ 1/3)
    have c : (1/3:Rat)*4=4/3 := by decide +kernel
    rw [← Rat.mul_assoc,c] at scaled
    have bound := Rat.le_trans htail scaled
    have id : v + (1/3)*v = (4/3)*v := by
      have k : (4/3:Rat) = 1+1/3 := by decide +kernel
      rw [k,Rat.add_mul,Rat.one_mul]
    rw [List.sum_cons,← id]
    exact Rat.add_le_add_left.mpr bound

/-- Summing all Mersenne-terminal increments above their smallest exponent
costs at most four thirds of the first increment. -/
theorem mersenne_geometric_tail (i : Nat) (others : List Nat) (floor : 2≤i)
    (sp : (i::others).Pairwise (fun a b => a+2 ≤ b)) :
    ((i::others).map (fun j => increment (2^j-1))).sum ≤ (4/3)*increment (2^i-1) := by
  have allFloor {j : Nat} (hj : j∈i::others) : 2≤j := by
    rcases List.mem_cons.mp hj with rfl|hj
    · exact floor
    · have := List.rel_of_pairwise_cons sp hj; omega
  apply quarter_sum
  · intro y mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show y∈(i::others).map (fun j => increment (2^j-1)) from mem)
    have := Nat.pow_le_pow_right (n:=2) (by decide) (allFloor hj)
    change 4 ≤ 2^j at this
    unfold increment
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))
  change ((i::others).map (fun j=>increment (2^j-1))).Pairwise _
  apply List.pairwise_map.mpr
  apply sp.imp_of_mem
  intro a b ha _ ab
  exact mersenne_increment_quarter (allFloor ha) ab

end Erdos1052UniformTail
