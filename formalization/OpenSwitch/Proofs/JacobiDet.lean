module

public import OpenSwitch.Proofs.DeterminantBits
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
Derive the adjugate and trace recurrences for determinant coefficients by polynomial
differentiation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


open Polynomial
abbrev ZPoly := Polynomial ℤ
abbrev PolyMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ZPoly

theorem derivative_determinant (M : PolyMatrix n) :
    derivative M.det = (M.adjugate * M.map derivative).trace := by
  have h (j : Fin n) : (M.adjugate * M.map derivative) j j =
      (M.updateCol j (fun i => derivative (M i j))).det := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [Matrix.det_apply',Matrix.trace]
  simp only [Matrix.diag_apply,h,Matrix.det_apply',_root_.map_sum,derivative_mul,
    derivative_intCast,zero_mul,zero_add,derivative_prod_finset,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [Matrix.updateCol_self]
  congr 2
  exact Finset.prod_congr rfl fun i hi =>
    (Matrix.updateCol_ne (Finset.mem_erase.mp hi).1).symm

def baseMatrix (A : IntMat n) : PolyMatrix n := 1 - (X:ZPoly) • A.map C
def adjCoeff (A : IntMat n) (k : ℕ) : IntMat n :=
  ((baseMatrix A).adjugate).map (fun p => p.coeff k)
def detCoeff (A : IntMat n) (k : ℕ) := A.charpolyRev.coeff k

theorem derivative_base (A : IntMat n) :
    derivative A.charpolyRev = -((baseMatrix A).adjugate * A.map C).trace := by
  have he : (baseMatrix A).map derivative = -A.map C := by
    apply Matrix.ext; intro i j
    by_cases h : i = j <;> simp [baseMatrix,h]
  change derivative (baseMatrix A).det = _
  rw [derivative_determinant,he,mul_neg,Matrix.trace_neg]

theorem coeff_product (A : IntMat n) (k : ℕ) (i j : Fin n) :
    (((baseMatrix A).adjugate * A.map C) i j).coeff k = (adjCoeff A k * A) i j := by
  simp only [adjCoeff,Matrix.mul_apply,Matrix.map_apply,finsetSum_coeff,coeff_mul_C]

theorem recurrence_trace (A : IntMat n) (k : ℕ) :
    (↑(k+1):ℤ) * detCoeff A (k+1) = -(adjCoeff A k * A).trace := by
  have h := congrArg (fun p : ZPoly => p.coeff k) (derivative_base A)
  simp only [coeff_derivative,coeff_neg,Matrix.trace,Matrix.diag_apply,finsetSum_coeff,
    coeff_product] at h
  rw [mul_comm,Nat.cast_add,Nat.cast_one]; exact h

theorem recurrence_matrix (A : IntMat n) :
    (baseMatrix A).adjugate = A.charpolyRev • (1 : PolyMatrix n) +
      (X:ZPoly) • ((baseMatrix A).adjugate * A.map C) := by
  have h := Matrix.adjugate_mul (baseMatrix A)
  conv at h => lhs; rhs; unfold baseMatrix
  rw [mul_sub,mul_one,Matrix.mul_smul] at h
  exact sub_eq_iff_eq_add.mp h


@[simp] theorem detCoeff_zero (A : IntMat n) : detCoeff A 0 = 1 := by
  rw [detCoeff,coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]

@[simp] theorem adjCoeff_zero (A : IntMat n) : adjCoeff A 0 = 1 := by
  conv => lhs; unfold adjCoeff; rw [recurrence_matrix]
  apply Matrix.ext; intro i j
  by_cases he : i = j <;> simp [he,coeff_zero_eq_eval_zero,Matrix.one_apply]

theorem adjCoeff_succ (A : IntMat n) (k : ℕ) :
    adjCoeff A (k+1) = detCoeff A (k+1) • (1 : IntMat n) + adjCoeff A k * A := by
  conv => lhs; unfold adjCoeff; rw [recurrence_matrix]
  apply Matrix.ext; intro i j
  by_cases he : i = j <;>
    simp only [he,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,coeff_add,coeff_X_mul,coeff_product] <;> simp [detCoeff]

theorem det_from_rev (A : IntMat n) : A.det = (-1)^n * detCoeff A n := by
  rw [Matrix.det_eq_sign_charpoly_coeff,detCoeff,← Matrix.reverse_charpoly,coeff_reverse,
    Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,revAt_le (le_refl _),Nat.sub_self]
end Decision
end OpenLoop
end
