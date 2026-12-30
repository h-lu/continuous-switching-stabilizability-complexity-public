module

public import OpenSwitch.Proofs.Lorentz

/-!
Bound the time coordinate of a boost on the Lorentz cone and compose the resulting lower
bounds.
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

variable {v : Vec 2} {θ a b : ℝ}

def dot (v : Vec 2) (X : Vec 3) := v 0*X 1 + v 1*X 2

theorem dot_bound (hv : length₂ v = 1) (hx : Lorentz X) : |dot v X| ≤ X 0 := by
  have ht : dot v X^2 ≤ X 1^2+X 2^2 := by
    unfold dot
    have hh := unit_sq hv
    have hu := sq_nonneg (v 0*X 2-v 1*X 1)
    linear_combination (X 1^2+X 2^2)*hh + hu
  obtain ⟨hp,hq⟩ := lor_quad.mp hx
  nlinarith [abs_nonneg (dot v X),sq_abs (dot v X)]

theorem boost_vec (v : Vec 2) (θ : ℝ) (X : Vec 3) :
    let q := dot v X
    let k := Real.sinh θ*X 0+(Real.cosh θ-1)*q
    (boost v θ).mulVec X =
      ![Real.cosh θ*X 0+Real.sinh θ*q,X 1+v 0*k,X 2+v 1*k] := by
  ext i; fin_cases i <;> simp [boost,dot,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

def interval (X : Vec 3) := X 0^2-X 1^2-X 2^2

theorem boost_interval (hv : length₂ v = 1) (θ : ℝ) (X : Vec 3) :
    interval ((boost v θ).mulVec X) = interval X := by
  rw [boost_vec]
  let k := Real.sinh θ*X 0+(Real.cosh θ-1)*dot v X
  change (Real.cosh θ*X 0+Real.sinh θ*dot v X)^2-(X 1+v 0*k)^2-(X 2+v 1*k)^2 =
    X 0^2-X 1^2-X 2^2
  unfold k dot
  have hh := unit_sq hv
  have hs := Real.cosh_sq_sub_sinh_sq θ
  linear_combination (X 0^2-(v 0*X 1+v 1*X 2)^2)*hs -
    (Real.sinh θ*X 0+(Real.cosh θ-1)*(v 0*X 1+v 1*X 2))^2*hh

theorem boost_time (hv : length₂ v = 1) (ht : 0 < θ) (hx : Lorentz X) :
    Real.exp (-θ)*X 0 ≤ ((boost v θ).mulVec X) 0 := by
  have hh := (abs_le.mp (dot_bound hv hx)).1
  have hs := Real.sinh_pos_iff.mpr ht
  have he : Real.exp (-θ) = Real.cosh θ - Real.sinh θ := by
    rw [Real.cosh_eq,Real.sinh_eq]; ring
  rw [boost_vec,he]
  change _ ≤ Real.cosh θ*X 0+Real.sinh θ*dot v X
  linarith [mul_le_mul_of_nonneg_left hh hs.le]

theorem boost_lor (hv : length₂ v = 1) (ht : 0 < θ) (hx : Lorentz X) :
    Lorentz ((boost v θ).mulVec X) := by
  apply lor_quad.mpr
  refine ⟨(mul_nonneg (Real.exp_pos _).le (lor_time hx)).trans (boost_time hv ht hx),?_⟩
  exact le_trans (lor_quad.mp hx).2 (boost_interval hv θ X).symm.le

theorem boost_least (hv : length₂ v = 1) (ht : 0 < θ) (hx : Lorentz X) :
    Real.exp (-θ)*leastValue X ≤ leastValue ((boost v θ).mulVec X) := by
  have hh := (least_cancel X (leastValue X)).mpr le_rfl
  have he := boost_lor hv ht hh
  have hr : leastValue ((boost v θ).mulVec timeVec) = Real.exp (-θ) := by
    rw [boost_vec]
    have hu : (v 0*Real.sinh θ)^2+(v 1*Real.sinh θ)^2 = Real.sinh θ^2 := by
      rw [mul_pow,mul_pow,← add_mul,unit_sq hv,one_mul]
    simp [dot,timeVec,leastValue,hu,Real.sqrt_sq (Real.sinh_pos_iff.mpr ht).le]
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul] at he
  have ha := least_add ((boost v θ).mulVec X-leastValue X • (boost v θ).mulVec timeVec)
    (leastValue X • (boost v θ).mulVec timeVec)
  rw [sub_add_cancel,least_smul (lor_iff.mp hx),hr] at ha
  linarith [lor_iff.mp he]

def Expands (M : Mat 3) (r : ℝ) : Prop := ∀ X, Lorentz X →
  Lorentz (M.mulVec X) ∧ r*X 0 ≤ M.mulVec X 0 ∧ r*leastValue X ≤ leastValue (M.mulVec X)

theorem Expands.mono {U : Mat 3} (h : Expands U b) (hab : a ≤ b) : Expands U a := by
  intro X hx
  obtain ⟨hl,ht,hm⟩ := h X hx
  exact ⟨hl,(mul_le_mul_of_nonneg_right hab (lor_time hx)).trans ht,
    (mul_le_mul_of_nonneg_right hab (lor_iff.mp hx)).trans hm⟩

theorem Expands.mul {U V : Mat 3} (hu : Expands U a) (hv : Expands V b) (ha : 0 ≤ a) :
    Expands (U*V) (a*b) := by
  intro X hx
  rw [← Matrix.mulVec_mulVec,mul_assoc,mul_assoc]
  obtain ⟨hl,ht,hm⟩ := hv X hx
  obtain ⟨hl',ht',hm'⟩ := hu _ hl
  exact ⟨hl',(mul_le_mul_of_nonneg_left ht ha).trans ht',
    (mul_le_mul_of_nonneg_left hm ha).trans hm'⟩

theorem Expands.smul {U : Mat 3} (h : Expands U b) (ha : 0 ≤ a) :
    Expands (a • U) (a*b) := by
  intro X hx
  obtain ⟨hl,ht,hm⟩ := h X hx
  rw [Matrix.smul_mulVec,least_smul ha,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_assoc]
  exact ⟨lor_smul ha hl,mul_le_mul_of_nonneg_left ht ha,mul_le_mul_of_nonneg_left hm ha⟩

theorem boost_bound (hv : length₂ v = 1) (ht : 0 < θ) :
    Expands (boost v θ) (Real.exp (-θ)) :=
  fun _ hx => ⟨boost_lor hv ht hx,boost_time hv ht hx,boost_least hv ht hx⟩

theorem boost_coarse (hv : length₂ v = 1) (ht : 0 < θ) :
    Expands (boost v θ) (1/(2*Real.cosh θ)) := by
  apply (boost_bound hv ht).mono
  rw [div_le_iff₀ (by positivity),Real.cosh_eq,Real.exp_neg]
  field_simp
  nlinarith [Real.exp_pos θ]

end PolyCircuit
end OpenLoop
end
