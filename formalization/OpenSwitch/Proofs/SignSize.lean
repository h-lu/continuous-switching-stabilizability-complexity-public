module

public import OpenSwitch.Proofs.ExteriorRows
public import OpenSwitch.Proofs.EdgeCap

/-!
Estimate sign readouts using the components of Lorentz vectors and the planar row bounds.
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

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

variable {R δ b : ℚ} {K : ℝ}

def RatioBound (K : ℝ) (X : Vec 3) := |X 2| ≤ 6*K*(X 0+X 1)

theorem RatioBound.scale {a : ℝ} (h : RatioBound K X) (ha : 0 ≤ a) :
    RatioBound K (a • X) := by
  simp only [RatioBound,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,← mul_add]
  rw [mul_left_comm (6*K)]
  exact mul_le_mul_of_nonneg_left h ha

theorem ratio_quad (hl : LetterList D R A) (p : List (Fin m)) (hy : Lorentz Y)
    (hk : 0 ≤ K) (hc : Condition K Y) :
    RatioBound K ((realMat (quad (discrete A p))).mulVec Y) := by
  let V := realMat (discrete A p)
  have hh : (V 0 0^2+V 0 1^2)*leastValue Y ≤ asReal (squaring (discrete A p 0)) ⬝ᵥ Y :=
    square_lower_real _ _
  rw [RatioBound,quad_first]
  refine (mixed_product hl p hy).trans ?_
  calc
    _ ≤ 6*(V 0 0^2+V 0 1^2)*(K*leastValue Y) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 6*K*((V 0 0^2+V 0 1^2)*leastValue Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem ratio_product (hl : LetterList D R A) (p : List (Fin m)) (hy : Lorentz Y)
    (hk : 0 ≤ K) (hc : Condition K Y) :
    RatioBound K (symAction (discrete A p) Y) := by
  rw [← actQ_eq,actQ,realMat_smul,Matrix.smul_mulVec,planar_det hl]
  have hd := hl.1
  exact (ratio_quad hl p hy hk hc).scale (by positivity)

def testSign (δ b : ℚ) (X : Vec 3) := asReal (signed δ b) ⬝ᵥ X

theorem sign_eval (δ b : ℚ) (X : Vec 3) :
    testSign δ b X = X 0+X 1 - 2*(δ:ℝ)*X 2+(b:ℝ)*(X 0-X 1) := by
  simp [testSign,signed,functional,asReal,dotProduct,Fin.sum_univ_three]
  ring

theorem least_first (X : Vec 3) : leastValue X ≤ X 0 + X 1 := by
  have hh : -X 1 ≤ rad X := by nlinarith [rad_sq X,rad_nonneg X,sq_nonneg (X 2)]
  change X 0-rad X ≤ _
  linarith

theorem first_lower (hb : 0 ≤ b) (hd : 0 < δ) (hk : 24*(δ:ℝ)*K ≤ 1)
    (hx : Lorentz X) (hr : RatioBound K X) :
    leastValue X/2 ≤ testSign δ b X := by
  have ht := (least_first X)
  have hi := (lor_iff.mp hx).trans ht
  have h₀ := mul_le_mul_of_nonneg_right hk hi
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hr) (Rat.cast_pos (K:=ℝ) |>.mpr hd).le
  have h₂ := mul_nonneg (Rat.cast_nonneg (K:=ℝ) |>.mpr hb)
    (sub_nonneg.mpr ((le_abs_self _).trans (lor_bound hx 1)))
  rw [sign_eval]
  linarith only [ht,h₀,h₁,h₂]

theorem sign_crude (hd : 0 < δ) (hu : δ ≤ 1/2) (hx : Lorentz X) :
    -X 0 ≤ testSign δ 0 X := by
  have hd' : 0 < (δ:ℝ) := by exact_mod_cast hd
  have hu' : (δ:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hu
  rw [sign_eval,Rat.cast_zero]
  linarith only [(lor_iff.mp hx).trans (least_first X),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (lor_bound hx 2)) hd'.le,
    mul_le_mul_of_nonneg_right hu' (lor_time hx)]

end PolyCircuit
end OpenLoop
end
