module

public import OpenSwitch.Proofs.PlaneSpectrum
/-! Oriented areas and the two-column change of basis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Plane

variable {L : Family m 2} {A B : Mat 2} {x y : Vec 2} {t s : ℝ}

def area (x y : Vec 2) := x 0 * y 1 - x 1 * y 0

def cols (x y : Vec 2) : Mat 2 := Matrix.of fun i => ![x i,y i]

@[simp] theorem cols₀ (x y : Vec 2) (i : Fin 2) : cols x y i 0 = x i := rfl
@[simp] theorem cols₁ (x y : Vec 2) (i : Fin 2) : cols x y i 1 = y i := rfl

theorem det_cols (x y : Vec 2) : (cols x y).det = area x y := by
  simp [Matrix.det_fin_two,area,mul_comm]

theorem pair_of_area (h : area x y ≠ 0) : InversePair (cols x y) (cols x y)⁻¹ := by
  have hu : IsUnit (cols x y).det := isUnit_iff_ne_zero.mpr ((det_cols x y).symm ▸ h)
  exact ⟨Matrix.mul_nonsing_inv _ hu,Matrix.nonsing_inv_mul _ hu⟩

theorem area_zero (hx : x ≠ 0) (h : area x y = 0) : ∃ c : ℝ, y = c • x := by
  unfold area at h
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro he; apply hx
      ext i; fin_cases i <;> simp [h0,he]
    refine ⟨y 1 / x 1,?_⟩
    ext i; fin_cases i
    · simp [h0,(mul_eq_zero.mp (show x 1 * y 0 = 0 by rw [h0] at h; linarith)).resolve_left h1]
    · simp [h1]
  · refine ⟨y 0 / x 0,?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp; field_simp; linarith

theorem area_eigen {a b : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : A.mulVec x = a • x) (he' : A.mulVec y = b • y) (hn : a ≠ b) : area x y ≠ 0 := by
  intro h
  obtain ⟨c,rfl⟩ := area_zero hx h
  apply hn
  apply smul_left_injective _ hy
  dsimp only
  rw [← he',Matrix.mulVec_smul,he,smul_comm]

def inBasis (x y : Vec 2) (A : Mat 2) := (cols x y)⁻¹ * A * cols x y

theorem left_col (h : area x y ≠ 0) (A : Mat 2) (i : Fin 2) :
    A.mulVec x i = x i * inBasis x y A 0 0 + y i * inBasis x y A 1 0 := by
  have he : cols x y * inBasis x y A = A * cols x y := by
    rw [inBasis,← mul_assoc,← mul_assoc,(pair_of_area h).st,one_mul]
  simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
    congrArg (fun B : Mat 2 => B i 0) he.symm

theorem right_col (h : area x y ≠ 0) (A : Mat 2) (i : Fin 2) :
    A.mulVec y i = x i * inBasis x y A 0 1 + y i * inBasis x y A 1 1 := by
  have he : cols x y * inBasis x y A = A * cols x y := by
    rw [inBasis,← mul_assoc,← mul_assoc,(pair_of_area h).st,one_mul]
  simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
    congrArg (fun B : Mat 2 => B i 1) he.symm

theorem bottom_left (h : area x y ≠ 0) (A : Mat 2) :
    area x y * inBasis x y A 1 0 = angular A x := by
  rw [angular,left_col h,left_col h,area]; ring

theorem top_right (h : area x y ≠ 0) (A : Mat 2) :
    area x y * inBasis x y A 0 1 = -angular A y := by
  rw [angular,right_col h,right_col h,area]; ring

theorem top_left (h : area x y ≠ 0) (A : Mat 2) :
    area x y * inBasis x y A 0 0 = area (A.mulVec x) y := by
  unfold area
  rw [left_col h,left_col h]; ring

theorem bottom_right (h : area x y ≠ 0) (A : Mat 2) :
    area x y * inBasis x y A 1 1 = area x (A.mulVec y) := by
  unfold area
  rw [right_col h,right_col h]; ring

theorem trace_basis (h : area x y ≠ 0) (A : Mat 2) :
    (inBasis x y A).trace = A.trace := by
  rw [inBasis,Matrix.trace_mul_comm,← mul_assoc,(pair_of_area h).st,one_mul]

theorem inBasis_mul (h : area x y ≠ 0) (A B : Mat 2) :
    inBasis x y (A*B) = inBasis x y A * inBasis x y B :=
  ((pair_of_area h).symm.mul _ _).symm

theorem inBasis_flow (h : area x y ≠ 0) (A : Mat 2) (t : ℝ) :
    inBasis x y (flow A t) = flow (inBasis x y A) t := ((pair_of_area h).symm.exp _ _).symm

theorem eigen_coordinates {a b : ℝ} (h : area x y ≠ 0)
    (hx : A.mulVec x = a • x) (hy : A.mulVec y = b • y) :
    inBasis x y A 1 0 = 0 ∧ inBasis x y A 0 1 = 0 ∧ inBasis x y A 1 1 = b := by
  refine ⟨mul_left_cancel₀ h ?_,mul_left_cancel₀ h ?_,mul_left_cancel₀ h ?_⟩
  · rw [bottom_left h,angular,hx]; simp; ring
  · rw [top_right h,angular,hy]; simp; ring
  · rw [bottom_right h,hy]; simp [area]; ring

end Plane
end OpenLoop
end
