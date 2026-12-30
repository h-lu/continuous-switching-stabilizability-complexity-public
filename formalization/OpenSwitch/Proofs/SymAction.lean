module

public import OpenSwitch.Proofs.PositiveLift
public import Mathlib.Tactic.FinCases

/-!
Realize the action on symmetric matrices over the rationals and prove the product rule.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

def quad (M : RatMat 2) : RatMat 3 :=
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  !![(a^2+b^2+c^2+d^2)/2,(a^2-b^2+c^2-d^2)/2,a*b+c*d;
     (a^2+b^2-c^2-d^2)/2,(a^2-b^2-c^2+d^2)/2,a*b-c*d;
     a*c+b*d,a*c-b*d,a*d+b*c]

def actQ (M : RatMat 2) : RatMat 3 := M.det⁻¹ • quad M

@[simp] theorem det_realMat (M : RatMat d) : (realMat M).det = M.det :=
  ((Rat.castHom ℝ).map_det M).symm

theorem quad_mul (M N : RatMat 2) : quad (M*N) = quad M * quad N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quad,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two] <;> ring

theorem actQ_mul (M N : RatMat 2) : actQ (M*N) = actQ M * actQ N := by
  simp only [actQ,quad_mul,Matrix.det_mul,mul_inv,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm]

@[simp] theorem actQ_one : actQ 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [actQ,quad,Matrix.one_apply]

@[simp] theorem actQ_neg (M : RatMat 2) : actQ (-M) = actQ M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [actQ,quad,Matrix.det_fin_two]

theorem actQ_eq (M : RatMat 2) (X : Vec 3) :
    (realMat (actQ M)).mulVec X = symAction M X := by
  simp only [actQ,realMat_smul,Rat.cast_inv,Matrix.smul_mulVec,symAction,det_realMat]
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,symCoords,storeSym,quad,Matrix.mul_apply,
    Fin.sum_univ_three,Fin.sum_univ_two,realMat] <;> first | left; ring | ring

theorem actQ_eq_iff (B : RatMat 3) :
    (∀ X, (realMat B).mulVec X = symAction M X) ↔ B = actQ M := by
  constructor
  · intro h
    have hh : realMat B = realMat (actQ M) :=
      Matrix.ext_of_mulVec_single fun i => (h _).trans (actQ_eq _ _).symm
    ext i j
    exact_mod_cast (show (B i j:ℝ) = ((actQ M i j):ℝ) from congrFun (congrFun hh i) j)
  · rintro rfl; exact actQ_eq M

theorem symAction_mul (M N : RatMat 2) (X : Vec 3) :
    symAction (M*N) X = symAction M (symAction N X) := by
  simp only [← actQ_eq,actQ_mul,realMat_mul,Matrix.mulVec_mulVec]

theorem symAction_smul (M : RatMat 2) (a : ℝ) (X : Vec 3) :
    symAction M (a • X) = a • symAction M X := by
  rw [← actQ_eq,← actQ_eq,Matrix.mulVec_smul]

@[simp] theorem symAction_one (X : Vec 3) : symAction 1 X = X := by
  simp [← actQ_eq]

end PolyCircuit
end OpenLoop
end
