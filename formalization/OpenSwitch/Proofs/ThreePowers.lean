module

public import OpenSwitch.Proofs.CyclicOrbits

/-!
Use three powers of a contracting letter to separate the required rows and columns.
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

def contracting (D : ℚ) := affineLetter D (2*(1-D))

theorem contracting_mul (D E : ℚ) : contracting D*contracting E = contracting (D*E) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [contracting,affineLetter,Matrix.mul_apply,Fin.sum_univ_two]; ring

@[simp] theorem contracting_one : contracting 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [contracting,affineLetter,Matrix.one_apply]

@[simp] theorem det_contracting (D : ℚ) : (contracting D).det = D := by
  simp [contracting,affineLetter,Matrix.det_fin_two]

theorem three_values {a b c d : ℝ} (hd : 0 < d) (he : d < 1)
    (h : ∀ n : ℕ, a + b*d^n + c*(d^n)^2 = 0) : a=0 ∧ b=0 ∧ c=0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have hx : d-1 ≠ 0 := sub_ne_zero.mpr he.ne
  have hy : d^2-1 ≠ 0 := sub_ne_zero.mpr (show d^2 < 1 by nlinarith).ne
  have hz : d^2-d ≠ 0 := sub_ne_zero.mpr (show d^2 < d by nlinarith).ne
  have h₃ : b+c*(d+1) = 0 := by
    apply mul_left_cancel₀ hx
    linear_combination h₁ - h₀
  have h₄ : b+c*(d^2+1) = 0 := by
    apply mul_left_cancel₀ hy
    linear_combination h₂ - h₀
  have hc : c=0 := by
    apply mul_left_cancel₀ hz
    linear_combination h₄-h₃
  simp [hc] at h₃
  exact ⟨by simpa [hc,h₃] using h₀,h₃,hc⟩

def Separates (D : ℚ) (l : QVec 3) :=
  ∀ X : Vec 3, (∀ k : ℕ, asReal l ⬝ᵥ (realMat (actQ (contracting (D^k)))).mulVec X = 0) → X=0

theorem col_poly (X : Vec 3) (q : ℚ) :
    (realMat (quad (contracting q))).mulVec (asReal storedStart) ⬝ᵥ X =
      2*(X 0+X 1) + (-4*(X 0+X 1)+2*X 2)*(q:ℝ) +
        ((5*X 0+3*X 1)/2-2*X 2)*(q:ℝ)^2 := by
  simp [realMat,contracting,quad,asReal,storedStart,affineLetter,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem col_separates (hd : 0 < D) (he : D < 1) (X : Vec 3)
    (h : ∀ k : ℕ, (realMat (actQ (contracting (D^k)))).mulVec (asReal storedStart) ⬝ᵥ X = 0) :
    X = 0 := by
  have hh (k : ℕ) := h k
  simp only [actQ,det_contracting,realMat_smul,Matrix.smul_mulVec,smul_dotProduct,smul_eq_mul,
    col_poly,Rat.cast_inv,Rat.cast_pow] at hh
  have ht : 0 < (D:ℝ) := by exact_mod_cast hd
  obtain ⟨h₀,h₁,h₂⟩ := three_values ht (show (D:ℝ) < 1 by exact_mod_cast he)
    (fun k => (mul_eq_zero.mp (hh k)).resolve_left (by positivity))
  ext i; fin_cases i
  · change X 0=0; linarith
  · change X 1=0; linarith
  · change X 2=0; linarith

theorem row_poly (X : Vec 3) (a b c q : ℚ) :
    asReal (functional a b c) ⬝ᵥ (realMat (quad (contracting q))).mulVec X =
    (a:ℝ)*(X 0+X 1+4*X 2+4*(X 0-X 1)) +
      (2*((b:ℝ)-2*a)*(X 2+2*(X 0-X 1)))*(q:ℝ) +
      (((c:ℝ)-4*b+4*a)*(X 0-X 1))*(q:ℝ)^2 := by
  simp [realMat,contracting,quad,asReal,functional,affineLetter,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem row_separates (hd : 0 < D) (he : D < 1) {a b c : ℚ}
    (ha : a ≠ 0) (hb : b-2*a ≠ 0) (hc : c-4*b+4*a ≠ 0) :
    Separates D (functional a b c) := by
  intro X h
  simp only [actQ,det_contracting,realMat_smul,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
    row_poly,Rat.cast_inv,Rat.cast_pow] at h
  have ht : 0 < (D:ℝ) := by exact_mod_cast hd
  obtain ⟨h₀,h₁,h₂⟩ := three_values ht (show (D:ℝ) < 1 by exact_mod_cast he)
    (fun k => (mul_eq_zero.mp (h k)).resolve_left (by positivity))
  have ha' := (mul_eq_zero.mp h₀).resolve_left (by exact_mod_cast ha)
  have hb' := (mul_eq_zero.mp h₁).resolve_left
    (mul_ne_zero (by norm_num) (by exact_mod_cast hb))
  have hc' := (mul_eq_zero.mp h₂).resolve_left (by exact_mod_cast hc)
  ext i; fin_cases i
  · change X 0=0; linarith
  · change X 1=0; linarith
  · change X 2=0; linarith

theorem square_separates (hd : 0 < D) (he : D < 1) {f : QVec 2}
    (h : f 0 < 0) (hf : f 1=1) : Separates D (squaring f) := by
  apply row_separates hd he
  · exact pow_ne_zero _ h.ne
  · rw [hf]; nlinarith
  · rw [hf]; nlinarith

theorem sign_separates (hd : 0 < D) (he : D < 1) {δ b : ℚ}
    (h : 0 < δ) (hb : 0 ≤ b) : Separates D (signed δ b) :=
  row_separates hd he one_ne_zero (by linarith) (by linarith)

end PolyCircuit
end OpenLoop
end
