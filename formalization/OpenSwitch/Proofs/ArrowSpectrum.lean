module

public import OpenSwitch.Proofs.Arrows

/-!
# The spectral test for an arrow

Elimination from the eigenvector equations suffices. Strict Hurwitz stability
will also be used when the quadratic form takes negative values.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {a b h : ℝ} {M : Mat n} {p : Vec n}

theorem root_ge (hab : b ≤ a) (hh : 0 ≤ h) : -b ≤ root a b h := by
  have hs := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg
    (show (0:ℝ) ≤ 4 by norm_num) hh) : (a-b)^2 ≤ (a-b)^2 + 4*h)
  rw [Real.sqrt_sq (sub_nonneg.mpr hab)] at hs
  unfold root
  linarith

theorem root_gt (hab : b ≤ a) (hh : 0 < h) : -b < root a b h := by
  have hs : a-b < Real.sqrt ((a-b)^2+4*h) :=
    (Real.lt_sqrt (sub_nonneg.mpr hab)).mpr (by linarith)
  unfold root
  linarith

theorem root_eq (hh : 0 ≤ h) :
    (root a b h + a) * (root a b h + b) = h := by
  unfold root
  nlinarith [Real.sq_sqrt (show 0 ≤ (a-b)^2 + 4*h by positivity)]

theorem root_sign (hab : b ≤ a) (hb : 0 < b) :
    root a b h < 0 ↔ h < a*b := by
  unfold root
  have hs := Real.sqrt_lt' (show 0 < a+b by linarith) (x := (a-b)^2 + 4*h)
  have he : (-a-b+Real.sqrt ((a-b)^2+4*h))/2 < 0 ↔
      Real.sqrt ((a-b)^2+4*h) < a+b := by constructor <;> intro h <;> linarith
  rw [he,hs]
  constructor <;> intro h <;> linarith

theorem root_boundary (hab : b ≤ a) (hb : 0 < b) : root a b (a*b) = 0 := by
  rw [root,show (a-b)^2 + 4*(a*b) = (a+b)^2 by ring,Real.sqrt_sq (by linarith)]
  ring

theorem arrow_quadratic {z : ℂ} (hz : z ∈ eig (arrow M a b p))
    (hza : z + (a:ℂ) ≠ 0) :
    (z+a)*(z+b) = (quad M p : ℂ) := by
  obtain ⟨x,hx,he⟩ := eig_iff.mp hz
  rw [complex_arrow] at he
  let y := x (Fin.last n)
  let v : CVec n := fun i => p i
  have ht (i : Fin n) : (z+a)*front x i = (complexify M).mulVec v i * y := by
    have h := congrFun he i.castSucc
    rw [arrow_top,Pi.smul_apply,smul_eq_mul] at h
    dsimp [front,y,v]
    linear_combination -h
  have hl : (z+b)*y = v ⬝ᵥ front x := by
    have h := congrFun he (Fin.last n)
    rw [arrow_last,Pi.smul_apply,smul_eq_mul] at h
    dsimp [v,y]
    linear_combination -h
  have hy : y ≠ 0 := by
    intro hy
    apply hx
    ext i : 1
    cases i using Fin.lastCases with
    | last => exact hy
    | cast i =>
      have hi := ht i
      rw [hy,mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left hza
  have hq : v ⬝ᵥ (complexify M).mulVec v = (quad M p : ℂ) := by
    simp [v,complexify,quad,Matrix.mulVec,dotProduct]
  apply mul_right_cancel₀ hy
  rw [mul_assoc,hl,← hq]
  simp only [dotProduct,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,ht,mul_assoc]

theorem arrow_real_quadratic (hab : b ≤ a) {z : ℂ} (hz : z ∈ eig (arrow M a b p))
    (h : -b < z.re) : (z.re+a)*(z.re+b) = quad M p := by
  have hza : z + (a:ℂ) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    linarith
  have he := arrow_quadratic hz hza
  have hi := congrArg Complex.im he
  simp only [Complex.mul_im,Complex.add_im,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_im,add_zero] at hi
  have him : z.im = 0 := by
    have he' : ((z.re + a) + (z.re + b))*z.im = 0 := by linarith
    exact (mul_eq_zero.mp he').resolve_left (by linarith)
  simpa [Complex.mul_re,him] using congrArg Complex.re he

theorem arrow_hurwitz (hab : b ≤ a) (hb : 0 < b) (hq : quad M p < a*b) :
    Hurwitz (arrow M a b p) := by
  intro z hz
  by_contra! h
  have he := arrow_real_quadratic hab hz (by linarith)
  nlinarith [mul_nonneg h (by linarith : 0 ≤ a+b),sq_nonneg z.re]

theorem arrow_abscissa_le (hab : b ≤ a) (hq : 0 ≤ quad M p) :
    abscissa (arrow M a b p) ≤ root a b (quad M p) := by
  obtain ⟨z,hz,he⟩ := (abscissa_max (arrow M a b p)).1
  rw [← he]
  by_contra! h
  have hl := root_ge hab hq
  have eq := arrow_real_quadratic hab hz (hl.trans_lt h)
  have hs := mul_pos (sub_pos.mpr h)
    (show 0 < z.re + root a b (quad M p) + a + b by linarith)
  linarith [root_eq (a := a) (b := b) hq]

end OpenLoop
end
