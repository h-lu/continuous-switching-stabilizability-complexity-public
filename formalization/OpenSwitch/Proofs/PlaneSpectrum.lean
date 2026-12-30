module

public import OpenSwitch.Proofs.SineEig
public import OpenSwitch.Proofs.Critical
/-! Two-dimensional spectral formulas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Plane

variable {L : Family m 2} {A B : Mat 2} {x y : Vec 2} {t s : ℝ}

def disc (A : Mat 2) := A.trace^2 - 4*A.det

theorem characteristic {z : ℂ} :
    z ∈ eig A ↔ z^2 - A.trace*z + A.det = 0 := by
  rw [eig_iff_det]
  apply eq_iff_eq_cancel_right.mpr
  simp [Matrix.det_fin_two,Matrix.trace_fin_two,complexify]
  ring

theorem square_eq {z : ℂ} :
    z ∈ eig A ↔ (2*z-A.trace)^2 = (disc A:ℂ) := by
  rw [characteristic,disc]
  push_cast
  constructor
  · intro h; linear_combination 4*h
  · intro h; linear_combination h/4

theorem real_root {a : ℝ} (h : (2*a-A.trace)^2 = disc A) :
    ∃ x : Vec 2, x ≠ 0 ∧ A.mulVec x = a • x := by
  have hd : (a • (1:Mat 2) - A).det = 0 := by
    simp [disc,Matrix.trace_fin_two,Matrix.det_fin_two] at h ⊢
    linarith
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at he
  exact ⟨v,hv,he.symm⟩

theorem bound_re {z : ℂ} (hz : z ∈ eig A) :
    2*z.re - A.trace ≤ Real.sqrt (disc A) := by
  by_cases h : 2*z.re - A.trace ≤ 0
  · exact h.trans (Real.sqrt_nonneg _)
  have he := square_eq.mp hz
  have hi := congrArg Complex.im he
  simp [pow_two,Complex.mul_im] at hi
  have hz0 : z.im = 0 := (mul_eq_zero.mp
    (show (2*z.re - A.trace) * z.im = 0 by linarith)).resolve_left
      (ne_of_gt (lt_of_not_ge h))
  have hr := congrArg Complex.re he
  simp [pow_two,Complex.mul_re,hz0] at hr
  rw [← hr,← pow_two,Real.sqrt_sq_eq_abs]
  exact le_abs_self _

theorem abscissa_eq (A : Mat 2) :
    abscissa A = (A.trace + Real.sqrt (disc A))/2 := by
  apply le_antisymm
  · obtain ⟨z,hz,he⟩ := (abscissa_max A).1
    linarith [bound_re hz]
  · by_cases hd : 0 ≤ disc A
    · let a := (A.trace + Real.sqrt (disc A))/2
      have h : (a:ℂ) ∈ eig A := by
        rw [square_eq]
        have hh : (2*a-A.trace)^2 = disc A := by
          rw [show 2*a-A.trace = Real.sqrt (disc A) by unfold a; ring,Real.sq_sqrt hd]
        exact_mod_cast hh
      exact eig_le_abscissa h
    · let z : ℂ := (A.trace + (Real.sqrt (-disc A):ℂ) * Complex.I)/2
      have h : z ∈ eig A := by
        rw [square_eq,show 2*z-A.trace = (Real.sqrt (-disc A):ℂ) * Complex.I by
          unfold z; ring,mul_pow,Complex.I_sq,← Complex.ofReal_pow,
          Real.sq_sqrt (by linarith : 0 ≤ -disc A)]
        simp
      have he := eig_le_abscissa h
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hd)]
      simpa [z,div_eq_mul_inv] using he

theorem abscissa_continuous : Continuous (abscissa (d := 2)) := by
  simp_rw [funext abscissa_eq]
  unfold disc
  fun_prop

theorem real_pair (ht : A.trace < 0) (hn : 0 ≤ abscissa A) :
    ∃ (a b : ℝ) (x y : Vec 2), x ≠ 0 ∧ y ≠ 0 ∧ A.mulVec x = a • x ∧ A.mulVec y = b • y ∧
      0 ≤ a ∧ b < 0 ∧ a+b = A.trace := by
  rw [abscissa_eq] at hn
  have hd : 0 ≤ disc A := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at hn
    linarith
  let a := (A.trace + Real.sqrt (disc A))/2
  let b := (A.trace - Real.sqrt (disc A))/2
  obtain ⟨x,hx,hxe⟩ := real_root (A := A) (a := a) (by
    rw [show 2*a-A.trace = Real.sqrt (disc A) by unfold a; ring,Real.sq_sqrt hd])
  obtain ⟨y,hy,hye⟩ := real_root (A := A) (a := b) (by
    rw [show 2*b-A.trace = -Real.sqrt (disc A) by unfold b; ring,neg_sq,Real.sq_sqrt hd])
  exact ⟨a,b,x,y,hx,hy,hxe,hye,hn,by unfold b; linarith,by unfold a b; ring⟩

theorem diagonal_pos (h : A 1 0 = 0) (hp : 0 < abscissa A) : 0 < A 0 0 ∨ 0 < A 1 1 := by
  have ha : disc A = (A 0 0 - A 1 1)^2 := by
    rw [disc,Matrix.trace_fin_two,Matrix.det_fin_two,h]
    ring
  rw [abscissa_eq,ha,Real.sqrt_sq_eq_abs,Matrix.trace_fin_two] at hp
  cases le_total (A 0 0) (A 1 1) with
  | inl hle => rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hp; right; linarith
  | inr hle => rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hp; left; linarith

end Plane
end OpenLoop
end
