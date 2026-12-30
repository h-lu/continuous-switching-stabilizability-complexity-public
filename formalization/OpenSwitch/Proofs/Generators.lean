module

public import OpenSwitch.Proofs.Representation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FinCases
/-! Two generators for the clock coordinate and its sine. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Coefficient

variable {I J : Type} [Fintype I] [Fintype J] {f g : ℕ → Vec m → ℝ}

def single (k : Fin m) (A : Matrix I I ℚ) : Fin m → Matrix I I ℚ :=
  fun j => if j = k then A else 0

theorem single_comm (k : Fin m) (A : Matrix I I ℚ) (i j : Fin m) :
    Commute (toField ℝ (single k A i)) (toField ℝ (single k A j)) := by
  unfold single
  split_ifs <;> simp [Commute,SemiconjBy]

theorem single_pure (k : Fin m) (A : Matrix I I ℚ) (h : Pure (toField ℂ A)) (i : Fin m) :
    Pure (toField ℂ (single k A i)) := by
  unfold single
  split
  · exact h
  · rw [cast_zero]; exact Pure.zero

theorem velocity_single (k : Fin m) (A : Matrix I I ℚ) (t : Vec m) (x : I → ℝ) (i : I) :
    velocity (single k A) t x i = t k * (toField ℝ A).mulVec x i := by
  unfold velocity
  rw [Finset.sum_eq_single k]
  · simp [single]
  · intro j _ hj; simp [single,hj]
  · simp

def nilGen : RatMat 2 := !![0,1;0,0]
def rotGen : RatMat 2 := !![0,-1;1,0]

theorem pure_square (B : Matrix I I ℂ) (a : ℂ) (hb : B * B = a • (1 : Matrix I I ℂ))
    (ha : ∀ z : ℂ, z*z = a → z.re = 0) : Pure B := by
  intro z x hx he
  have h : a • x = (z*z) • x := by
    calc
      a • x = (a • (1 : Matrix I I ℂ)).mulVec x := by rw [Matrix.smul_mulVec,Matrix.one_mulVec]
      _ = (z*z) • x := by rw [← hb,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,he,mul_smul]
  exact ha _ (smul_left_injective _ hx h.symm)

theorem nil_pure : Pure (toField ℂ nilGen) := by
  apply pure_square _ 0
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [toField,nilGen,Matrix.mul_apply,Fin.sum_univ_two]
  · intro z hz; rw [mul_self_eq_zero.mp hz,Complex.zero_re]

theorem rot_pure : Pure (toField ℂ rotGen) := by
  apply pure_square _ (-1)
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [toField,rotGen,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  · intro z hz
    have h : z*z = Complex.I*Complex.I := by rw [hz,Complex.I_mul_I]
    rcases mul_self_eq_mul_self_iff.mp h with h|h <;> simp [h]

theorem Represented.time (k : Fin m) : Represented (fun _ t => t k) := by
  refine ⟨Fin 2,inferInstance,inferInstance,⟨⟨single k nilGen,single_comm k _,
    single_pure k _ nil_pure,![0,1],fun _ => ![1,0],fun _ => Primrec.const _,
    fun t r => ![r*t k,1],?_,?_,?_⟩⟩⟩
  · intro t i; fin_cases i <;> simp
  · intro t r i
    rw [velocity_single]
    fin_cases i
    · simpa [toField,nilGen,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
        (hasDerivAt_id' r).mul_const (t k)
    · simpa [toField,nilGen,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
        hasDerivAt_const r (1:ℝ)
  · simp [Fin.sum_univ_two]

theorem Represented.sine (k : Fin m) : Represented (fun _ t => Real.sin (t k)) := by
  refine ⟨Fin 2,inferInstance,inferInstance,⟨⟨single k rotGen,single_comm k _,
    single_pure k _ rot_pure,![1,0],fun _ => ![0,1],fun _ => Primrec.const _,
    fun t r => ![Real.cos (r*t k),Real.sin (r*t k)],?_,?_,?_⟩⟩⟩
  · intro t i; fin_cases i <;> simp
  · intro t r i
    rw [velocity_single]
    fin_cases i
    · simpa [toField,rotGen,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using
        ((hasDerivAt_id' r).mul_const (t k)).cos
    · simpa [toField,rotGen,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using
        ((hasDerivAt_id' r).mul_const (t k)).sin
  · simp [Fin.sum_univ_two]

end Coefficient
end OpenLoop
end
