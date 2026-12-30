module

public import OpenSwitch.Proofs.ArrowTable

/-!
Clear rational denominators and bound the bit lengths of the resulting integers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Timed

def denominator (A : RatMat n) := ∏ i, ∏ j, (A i j).den
def integerize (D : ℕ) (q : ℚ) : ℤ := q.num * (D/q.den : ℕ)
def bitHeight (q : ℚ) := max q.num.natAbs.size q.den.size
def denomBits (n m : ℕ) := m*n*n

theorem denom_pos (A : RatMat n) : 0 < denominator A :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem den_dvd (A : RatMat n) (i j : Fin n) : (A i j).den ∣ denominator A :=
  dvd_trans (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j))
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (Finset.mem_univ i))

theorem integerize_cast {D : ℕ} {q : ℚ} (hd : q.den ∣ D) :
    (integerize D q : ℝ) = D*(q:ℝ) := by
  have he : ((D/q.den : ℕ):ℝ) * q.den = D := by exact_mod_cast Nat.div_mul_cancel hd
  have hp : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  unfold integerize
  rw [Int.cast_mul,Int.cast_natCast,Rat.cast_def]
  field_simp
  linear_combination (q.num : ℝ)*he

theorem wt_height (x : ℚ) : bitHeight x ≤ weight x := by
  rw [wt_rat,bitHeight]
  omega

theorem ht_entry (A : RatMat n) (i j : Fin n) : bitHeight (A i j) ≤ weight (rows A) := by
  have hi : List.ofFn (A i) ∈ rows A := List.mem_ofFn.mpr ⟨i,rfl⟩
  have hj : A i j ∈ List.ofFn (A i) := List.mem_ofFn.mpr ⟨j,rfl⟩
  exact (wt_height _).trans ((wt_mem hj).trans (wt_mem hi))

theorem denom_le (A : RatMat n) : denominator A ≤ 2^denomBits n (weight (rows A)) := by
  rw [denomBits,pow_mul,pow_mul]
  let B := 2^weight (rows A)
  have he : denominator A ≤ ∏ _i : Fin n, ∏ _j : Fin n, B := by
    refine Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ => ?_
    exact (Nat.size_le.mp ((le_max_right ..).trans (ht_entry A i j))).le
  simpa [B] using he

def integerBits (n m : ℕ) := m + denomBits n m

theorem integerize_le (A : RatMat n) (i j : Fin n) :
    (integerize (denominator A) (A i j)).natAbs ≤ 2^integerBits n (weight (rows A)) := by
  rw [integerize,Int.natAbs_mul,Int.natAbs_natCast,integerBits,pow_add]
  exact Nat.mul_le_mul (Nat.size_le.mp ((le_max_left ..).trans (ht_entry A i j))).le
    ((Nat.div_le_self ..).trans (denom_le A))

end Timed

end OpenLoop
end
