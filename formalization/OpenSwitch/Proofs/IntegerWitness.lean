module

public import OpenSwitch.Proofs.SmallSupport
public import OpenSwitch.Proofs.DeterminantBits
public import OpenSwitch.Proofs.CommonDen

/-!
Solve on a minimal support, clear denominators and bound an integer certificate of strict
negativity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace ArrowProof
open Timed

def integerMatrix (A : RatMat n) (x : Vec n) : IntMat n := Matrix.of fun i j =>
  if x i = 0 then (if i = j then (denominator A : ℤ) else 0)
  else integerize (denominator A) (A i j)

def integerRhs (A : RatMat n) (x : Vec n) : Fin n → ℤ :=
  fun i => if x i = 0 then 0 else -(denominator A : ℤ)

theorem cast_matrix (A : RatMat n) (x : Vec n) :
    castIntMat (integerMatrix A x) = (denominator A : ℝ) • restrictedRows (realMat A) x := by
  ext i j
  by_cases hi : x i = 0
  · simp only [integerMatrix,castIntMat,restrictedRows,Matrix.map_apply,Matrix.smul_apply,Matrix.of_apply,hi,ite_true]
    by_cases hj : i = j <;> simp [unit,hj]
  · simp [integerMatrix,castIntMat,restrictedRows,realMat,hi,integerize_cast (den_dvd A i j)]

theorem cast_rhs (A : RatMat n) (x : Vec n) :
    (fun i => (integerRhs A x i : ℝ)) = (denominator A : ℝ) • rhs x := by
  funext i
  by_cases hi : x i = 0 <;> simp [integerRhs,rhs,hi]

def limitBits (n m : ℕ) := detBits n (integerBits n m)

theorem short_vector (A : RatMat n) (x : Vec n) (i : Fin n) :
    ((integerMatrix A x).cramer (integerRhs A x) i).natAbs.size ≤ limitBits n (weight (rows A)) := by
  have hd : denominator A ≤ 2 ^ integerBits n (weight (rows A)) :=
    (denom_le A).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  apply cramer_short
  · intro j k
    simp only [integerMatrix,Matrix.of_apply]
    split
    · split <;> simp [hd]
    · exact integerize_le ..
  · intro j
    unfold integerRhs
    split <;> simp [hd]

theorem short_negative {A : RatMat n} (hn : 0 < n) (hA : Symmetric (realMat A))
    (hh : minimumQ (realMat A) < 0) :
    ∃ z : Fin n → ℕ, (∀ i, (z i).size ≤ limitBits n (weight (rows A))) ∧
      quad (realMat A) (fun i => z i) < 0 := by
  obtain ⟨x,hx,hns⟩ := nonsingular (exists_stationary hn hA hh)
  let B := integerMatrix A x
  let b := integerRhs A x
  have he : (castIntMat B).mulVec x = fun i => (b i : ℝ) := by
    unfold B b
    rw [cast_matrix,Matrix.smul_mulVec,hx.solve,cast_rhs]
  have hdet : (castIntMat B).det ≠ 0 := by
    unfold B
    rw [cast_matrix,Matrix.det_smul]
    have hpos : 0 < (denominator A : ℝ) := by exact_mod_cast denom_pos A
    exact mul_ne_zero (pow_ne_zero _ hpos.ne') hns
  refine ⟨fun i => (B.cramer b i).natAbs,short_vector A x,?_⟩
  have hv : (fun i => ((B.cramer b i).natAbs:ℝ)) = |(castIntMat B).det| • x := by
    funext i
    have hf : ((B.cramer b i).natAbs:ℝ) = |(B.cramer b i:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    rw [hf,cramer_scale B b x he,abs_mul,abs_of_nonneg (hx.1 i)]
    rfl
  rw [hv,quad_smul]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (abs_ne_zero.mpr hdet)) hx.negative
end ArrowProof

end OpenLoop
end
