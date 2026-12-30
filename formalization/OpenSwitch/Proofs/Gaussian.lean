module

public import OpenSwitch.Proofs.SymFactors

/-!
Factor planar changes of basis by elimination and choose an eigenbasis of positive determinant.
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

theorem pivot_factors (hM : 0 < M.det) (ha : M 0 0 ≠ 0) : Factors M 7 := by
  have hd : 0 < M 0 0*(M.det/M 0 0) - 0^2 := by
    rw [mul_div_cancel₀ _ ha]; simpa
  have he : M = (shear (M 1 0/M 0 0)).transpose * square (M 0 0) 0 (M.det/M 0 0)
      * shear (M 0 1/M 0 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,square,shear,Fin.sum_univ_two,Matrix.det_fin_two,ha] <;> field_simp; ring
  rw [he]
  exact ((transpose_factors _).mul (sym_factor hd)).mul (shear_factors _)

theorem factors (hM : 0 < M.det) : Factors M 10 := by
  by_cases ha : M 0 0 = 0
  · have hc : M 1 0 ≠ 0 := by
      intro h
      simp [Matrix.det_fin_two,h,ha] at hM
    have hh : 0 < (shear 1 * M).det := by
      rw [Matrix.det_mul,show (shear 1).det = 1 by simp [Matrix.det_fin_two,shear],one_mul]
      exact hM
    have hp : (shear 1*M) 0 0 ≠ 0 := by simp [Matrix.mul_apply,Fin.sum_univ_two,shear,ha,hc]
    have he : shear (-1)*shear 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply,Fin.sum_univ_two,shear,Matrix.one_apply]
    simpa only [← mul_assoc,he,one_mul] using (shear_factors (-1)).mul (pivot_factors hh hp)
  · exact (pivot_factors hM ha).mono (by decide)

def diagD (D : ℚ) := square 1 0 D

theorem eig_frame (hD : D < 1) (hs : PlanarSpectrum M D) :
    ∃ B : RatMat 2, B.det ≠ 0 ∧ M*B = B*diagD D := by
  have ht : M 0 0+M 1 1 = 1+D := by simpa [Matrix.trace,Fin.sum_univ_two] using hs.1
  have hd : M 0 0*M 1 1-M 0 1*M 1 0 = D := by simpa only [Matrix.det_fin_two] using hs.2
  by_cases hb : M 0 1 = 0
  · by_cases hc : M 1 0 = 0
    · have hi : M 0 0 = 1 ∨ M 0 0 = D := by
        rw [hb,zero_mul,sub_zero] at hd
        have he : (M 0 0 - 1)*(M 0 0-D) = 0 := by linear_combination M 0 0 * ht - hd
        exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp
      rcases hi with he|he
      · have hd' : M 1 1 = D := by linarith
        refine ⟨1,by simp,?_⟩
        rw [mul_one,one_mul]
        ext i j; fin_cases i <;> fin_cases j <;> simp [diagD,square,he,hd',hb,hc]
      · have hd' : M 1 1 = 1 := by linarith
        refine ⟨!![0,1;1,0],by norm_num [Matrix.det_fin_two],?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply,Fin.sum_univ_two,diagD,square,he,hd',hb,hc]
    · refine ⟨!![1-M 1 1,D-M 1 1;M 1 0,M 1 0],?_,?_⟩
      · simp [Matrix.det_fin_two]
        rw [← sub_mul,sub_sub_sub_cancel_right]
        exact mul_ne_zero (sub_ne_zero.mpr hD.ne') hc
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply,Fin.sum_univ_two,diagD,square] <;>
          first | ring1 | linear_combination ht - hd | linear_combination D * ht - hd
  · refine ⟨!![M 0 1,M 0 1;1-M 0 0,D-M 0 0],?_,?_⟩
    · simp [Matrix.det_fin_two]
      rw [← mul_sub,sub_sub_sub_cancel_right]
      exact mul_ne_zero hb (sub_ne_zero.mpr hD.ne)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,diagD,square] <;>
        first | ring1 | linear_combination ht - hd | linear_combination D * ht - hd

theorem positive_frame (hD : D < 1) (hs : PlanarSpectrum M D) :
    ∃ B : RatMat 2, 0 < B.det ∧ M = B*diagD D*B⁻¹ := by
  obtain ⟨B,hB,he⟩ := eig_frame hD hs
  have hh (A : RatMat 2) (ha : A.det ≠ 0) (hf : M*A=A*diagD D) :
      M=A*diagD D*A⁻¹ := by
    rw [← hf,mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),mul_one]
  rcases hB.lt_or_gt with hb|hb
  · let F := diagD (-1)
    have hd : 0 < (B*F).det := by simp [Matrix.det_mul,F,diagD,square,Matrix.det_fin_two] at *; linarith
    have hc : diagD D*F=F*diagD D := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F,diagD,square,Matrix.mul_apply,Fin.sum_univ_two]
    exact ⟨_,hd,hh _ hd.ne' (by rw [← mul_assoc,he,mul_assoc,hc,mul_assoc])⟩
  · exact ⟨_,hb,hh _ hB he⟩

end PolyCircuit
end OpenLoop
end
