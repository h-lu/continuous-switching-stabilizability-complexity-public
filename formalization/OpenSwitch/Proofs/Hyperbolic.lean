module

public import OpenSwitch.Proofs.SymAction
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
Recognize Lorentz boosts by rational identities and relate the axis parameters to exponentials.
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

def boostForm {K : Type} [Field K] (c a b : K) : Matrix (Fin 3) (Fin 3) K :=
  !![c,a,b;a,1+a^2/(c+1),a*b/(c+1);b,a*b/(c+1),1+b^2/(c+1)]

theorem boost_formula (v : Vec 2) (θ : ℝ) :
    boost v θ = boostForm (Real.cosh θ) (Real.sinh θ*v 0) (Real.sinh θ*v 1) := by
  have hp := Real.cosh_pos θ
  have he (a b : ℝ) :
      Real.sinh θ*a*(Real.sinh θ*b)/(Real.cosh θ+1) = (Real.cosh θ-1)*a*b := by
    rw [div_eq_iff (by linarith)]
    linear_combination -a*b*Real.cosh_sq_sub_sinh_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boost,boostForm,pow_two,he] <;> ring

theorem unit_sq {v : Vec 2} (h : length₂ v = 1) : v 0^2+v 1^2 = 1 := by
  simp only [length₂,Fin.sum_univ_two] at h
  rw [← Real.sq_sqrt (by positivity : 0 ≤ v 0^2+v 1^2),h,one_pow]

theorem unit_of_sq {v : Vec 2} (h : v 0^2+v 1^2 = 1) : length₂ v = 1 := by
  simp only [length₂,Fin.sum_univ_two,h,Real.sqrt_one]

@[simp] theorem cast_boostForm (c a b : ℚ) :
    realMat (boostForm c a b) = boostForm (c:ℝ) (a:ℝ) (b:ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realMat,boostForm]

theorem isBoost_of_form {c a b : ℚ} (hc : 1 < c) (he : a^2+b^2=c^2-1) :
    IsBoost (boostForm c a b) := by
  have hc' : 1 < (c:ℝ) := by exact_mod_cast hc
  let θ := Real.arcosh c
  have hθ := Real.arcosh_pos hc'
  have hh : Real.cosh θ = c := Real.cosh_arcosh hc'.le
  have hs : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  let v : Vec 2 := ![a/Real.sinh θ,b/Real.sinh θ]
  have ha : Real.sinh θ*v 0 = a := mul_div_cancel₀ _ hs.ne'
  have hb : Real.sinh θ*v 1 = b := mul_div_cancel₀ _ hs.ne'
  refine ⟨v,θ,unit_of_sq ?_,hθ,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hs.ne')
    rw [mul_add,← mul_pow,← mul_pow,ha,hb,mul_one,Real.sinh_sq,hh]
    exact_mod_cast he
  · rw [cast_boostForm,boost_formula,ha,hb,hh]

theorem form_of_boost {B : RatMat 3} (h : IsBoost B) :
    1 < B 0 0 ∧ B 0 1^2+B 0 2^2 = B 0 0^2-1 ∧ B = boostForm (B 0 0) (B 0 1) (B 0 2) := by
  obtain ⟨v,θ,hv,ht,he⟩ := h
  have h₀ : (B 0 0:ℝ) = Real.cosh θ := congrFun (congrFun he 0) 0
  have h₁ : (B 0 1:ℝ) = Real.sinh θ*v 0 := congrFun (congrFun he 0) 1
  have h₂ : (B 0 2:ℝ) = Real.sinh θ*v 1 := congrFun (congrFun he 0) 2
  have hh : realMat B = realMat (boostForm (B 0 0) (B 0 1) (B 0 2)) := by
    rw [he,boost_formula,cast_boostForm,h₀,h₁,h₂]
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show 1 < (B 0 0:ℝ) by rw [h₀]; exact Real.one_lt_cosh.mpr ht.ne')
  · have hr : (B 0 1:ℝ)^2+(B 0 2:ℝ)^2=(B 0 0:ℝ)^2-1 := by
      rw [h₁,h₂,h₀,mul_pow,mul_pow,← mul_add,unit_sq hv,mul_one,Real.sinh_sq]
    exact_mod_cast hr
  · ext i j; exact Rat.cast_injective (α := ℝ) (congrFun (congrFun hh i) j)

theorem axis_eq (h : 0 < E) (u : QVec 2) :
    realMat (axisBoost E u) = boost (asReal u) (Real.log E) := by
  have hh : 0 < (E:ℝ) := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realMat,axisBoost,boost,asReal,Real.sinh_eq,Real.cosh_eq,Real.exp_neg,Real.exp_log hh]

theorem axis_isBoost (h : 1 < E) {u : QVec 2} (hu : length₂ (asReal u) = 1) :
    IsBoost (axisBoost E u) :=
  ⟨_,_,hu,Real.log_pos (by exact_mod_cast h),axis_eq (by linarith) _⟩

end PolyCircuit
end OpenLoop
end
