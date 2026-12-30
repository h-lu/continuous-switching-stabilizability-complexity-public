module

public import OpenSwitch.Proofs.DigitProgram
public import OpenSwitch.Proofs.Effective

/-!
Follow a rational line through a planar matrix and separate competing guards by their
distances.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Letters
variable {D R s x y ξ q : ℚ} {u v : QVec 2} {M : RatMat 2}

def Line (x : ℚ) (v : QVec 2) : Prop := v 1 ≠ 0 ∧ v 0 = x*v 1
def Near (s x : ℚ) := |x-s| < 1/4
def Far (R : ℚ) (v : QVec 2) := v ≠ 0 ∧ R*|v 1| ≤ |v 0|

theorem Line.eq (hu : Line x v) (hv : Line y v) : x = y :=
  mul_right_cancel₀ hu.1 (hu.2.symm.trans hv.2)

theorem Line.nonzero (hu : Line x v) : v ≠ 0 := by
  rintro rfl
  exact hu.1 rfl

theorem Near.wrong (h : Near s x) (he : 1 ≤ |s-ξ|) : 1/2 ≤ |x-ξ| := by
  have hh := abs_sub_le s x ξ
  rw [abs_sub_comm s x] at hh
  unfold Near at h
  linarith

theorem Near.large (h : Near s x) (he : 4 ≤ |s|) : 2 ≤ |x| := by
  have hh := abs_sub_abs_le_abs_sub s x
  rw [abs_sub_comm s x] at hh
  unfold Near at h
  linarith

theorem Near.same (h : Near s x) (g : Near ξ x) (he : 1 ≤ |s-ξ|) : False := by
  have ht := h.wrong he
  unfold Near at g
  linarith

theorem Line.map (hu : Line x u) (hd : M 1 0*x+M 1 1 ≠ 0)
    (he : M 0 0*x+M 0 1 = y*(M 1 0*x+M 1 1)) : Line y (M.mulVec u) := by
  have hh (i : Fin 2) : M.mulVec u i = (M i 0*x+M i 1)*u 1 := by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hu.2]
    ring
  exact ⟨by rw [hh]; exact mul_ne_zero hd hu.1,by rw [hh,hh,he,mul_assoc]⟩

theorem Line.affine (hu : Line x u) (hd : D ≠ 0) (he : x+ξ = y*D) :
    Line y ((affineLetter D ξ).mulVec u) := by
  apply hu.map
  · simpa [affineLetter] using hd
  · simpa [affineLetter] using he

theorem Line.far (hu : Line x u) (h : R ≤ |x|) : Far R u :=
  ⟨hu.nonzero,by rw [hu.2,abs_mul]; gcongr⟩

theorem far_iff (hu : Line x u) : Far R u ↔ R ≤ |x| := by
  refine ⟨fun h => ?_,hu.far⟩
  have ht := h.2
  rw [hu.2,abs_mul] at ht
  exact le_of_mul_le_mul_right ht (abs_pos.mpr hu.1)

structure Guards (D R ξ : ℚ) (M : RatMat 2) : Prop where
  spec : PlanarSpectrum M D
  preserve : ∀ x, Exterior R x → Exterior R ((realMat M).mulVec x)
  far : ∀ v, Far R v → Far R (M.mulVec v)
  wrong : ∀ x v, Line x v → 1/2 ≤ |x-ξ| → Far R (M.mulVec v)

theorem affine_spec (D c : ℚ) : PlanarSpectrum (affineLetter D c) D := by
  simp [PlanarSpectrum,affineLetter,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two]

theorem guards_of_close (hD : D ≠ 0) (hR : 4 < R) (hξ : 2*|ξ| < R)
    (hs : PlanarSpectrum M D)
    (h₁ : |M 0 0-1|+R*|M 1 0| ≤ 1/(4*R))
    (h₂ : |M 0 1+ξ|+R*|M 1 1| ≤ 1/8) : Guards D R ξ M := by
  have hR' : 0 < R := by linarith
  have h₃ : |M 0 0-1|+R*|M 1 0| ≤ 1/8 :=
    h₁.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ)<8)]; linarith)
  have low : 3/4 ≤ M 0 0 - R*|M 1 0| := by linarith [neg_le_abs (M 0 0-1)]
  have high : |M 0 1|+R*|M 1 1| ≤ 3/4*R := by
    linarith [show |M 0 1| ≤ |M 0 1+ξ|+|ξ| by simpa using abs_sub (M 0 1+ξ) ξ]
  have extQ (v : QVec 2) (hv : R*|v 1| ≤ v 0) :
      R*|M.mulVec v 1| ≤ M.mulVec v 0 := by
    have hv₀ : 0 ≤ v 0 := (by positivity : 0 ≤ R*|v 1|).trans hv
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    have hh := mul_le_mul_of_nonneg_left (abs_add_le (M 1 0*v 0) (M 1 1*v 1)) hR'.le
    have ht := neg_le_abs (M 0 1*v 1)
    rw [abs_mul,abs_mul,abs_of_nonneg hv₀] at hh
    rw [abs_mul] at ht
    linarith [mul_le_mul_of_nonneg_right low hv₀,
      mul_le_mul_of_nonneg_right high (abs_nonneg (v 1))]
  have hn (v : QVec 2) (hv : v ≠ 0) (hd : D ≠ 0) : M.mulVec v ≠ 0 := by
    intro hh
    exact hv (Matrix.mulVec_injective_of_isUnit (show IsUnit M by
      rw [Matrix.isUnit_iff_isUnit_det,hs.2]; exact isUnit_iff_ne_zero.mpr hd)
      (hh.trans (Matrix.mulVec_zero M).symm))
  have hfar (v : QVec 2) (hv : Far R v) : Far R (M.mulVec v) := by
    refine ⟨hn _ hv.1 hD,?_⟩
    rcases le_total 0 (v 0) with hh|hh
    · exact (extQ v (by simpa [abs_of_nonneg hh] using hv.2)).trans (le_abs_self _)
    · have he := extQ (-v) (by simpa [abs_of_nonpos hh] using hv.2)
      simpa [Matrix.mulVec_neg] using he.trans (le_abs_self _)
  refine ⟨hs,?_,hfar,?_⟩
  · intro v hv
    have hR'' : 0 < (R : ℝ) := by exact_mod_cast hR'
    have hl : (3:ℝ)/4 ≤ M 0 0 - (R:ℝ)*|((M 1 0 : ℚ):ℝ)| := by
      simpa using (Rat.cast_le (K := ℝ)).mpr low
    have hh : |((M 0 1 : ℚ):ℝ)|+(R:ℝ)*|((M 1 1 : ℚ):ℝ)| ≤ 3/4*R := by
      simpa using (Rat.cast_le (K := ℝ)).mpr high
    unfold Exterior at hv ⊢
    have hv₀ : 0 ≤ v 0 := (by positivity : 0 ≤ (R:ℝ)*|v 1|).trans hv
    simp only [realMat,Matrix.map_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    have hb := mul_le_mul_of_nonneg_left
      (abs_add_le ((M 1 0 : ℝ)*v 0) ((M 1 1 : ℝ)*v 1)) hR''.le
    have ht := neg_le_abs ((M 0 1 : ℝ)*v 1)
    rw [abs_mul,abs_mul,abs_of_nonneg hv₀] at hb
    rw [abs_mul] at ht
    linarith [mul_le_mul_of_nonneg_right hl hv₀,
      mul_le_mul_of_nonneg_right hh (abs_nonneg (v 1))]
  · intro x v hv hx
    by_cases he : R ≤ |x|
    · exact hfar v (hv.far he)
    have h₄ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg x)
    have h₅ : 1/(4*R)*|x| ≤ 1/4 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ)<4)]
      linarith
    have h₆ := mul_le_mul_of_nonneg_left (abs_add_le (M 1 0*x) (M 1 1)) hR'.le
    rw [abs_mul] at h₆
    have h₇ : |x-ξ| ≤ |M 0 0*x+M 0 1| + (|M 0 0-1| * |x|+|M 0 1+ξ|) := by
      have hh := abs_sub (M 0 0*x+M 0 1) ((M 0 0-1)*x+(M 0 1+ξ))
      rw [show M 0 0*x+M 0 1-((M 0 0-1)*x+(M 0 1+ξ)) = x-ξ by ring] at hh
      exact hh.trans (add_le_add_right (by simpa only [abs_mul] using abs_add_le ((M 0 0-1)*x) (M 0 1+ξ)) _)
    have h₈ : R*|M 1 0*x+M 1 1| ≤ |M 0 0*x+M 0 1| := by linarith
    refine ⟨hn _ hv.nonzero hD,?_⟩
    have hm (i : Fin 2) : M.mulVec v i = (M i 0*x+M i 1)*v 1 := by
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv.2]; ring
    rw [hm,hm,abs_mul,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₈ (abs_nonneg _)

end Letters
end OpenLoop
end
