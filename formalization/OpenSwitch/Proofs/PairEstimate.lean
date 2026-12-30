module

public import OpenSwitch.Proofs.GraphUpper
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Paired increments of AC functions and a quadratic identity on the positive orthant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace ACLine
variable {s t : ℝ} {f v : ℝ → ℝ}

theorem integrated (h : ACLine s t f v) (ht : s ≤ t) :
    IntervalIntegrable v volume s t ∧ (∫ r in s..t, v r) = f t - f s := by
  have hd : _root_.deriv f =ᵐ[volume.restrict (uIoc s t)] v := by
    rw [uIoc_of_le ht]
    exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h.deriv).mono
      (fun _ hr => hr.deriv)
  exact ⟨h.ac.intervalIntegrable_deriv.congr_ae hd,
    (intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mp hd.symm)).trans
      h.ac.integral_deriv_eq_sub⟩

theorem rate (h : ACLine s t f v) (ht : s ≤ t) {k : ℝ} (hv : ∀ r ∈ Icc s t, k ≤ v r) :
    (t-s)*k ≤ f t - f s := by
  obtain ⟨hi,he⟩ := h.integrated ht
  simpa only [he,intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on ht intervalIntegrable_const hi hv

theorem paired (h : ACLine 0 t f v) (ht : 0 ≤ t) {k : ℝ}
    (hv : ∀ r ∈ Icc 0 (t/2), k ≤ v r + v (r+t/2)) : (t/2)*k ≤ f t - f 0 := by
  have ht' : 0 ≤ t/2 := by positivity
  have ht'' : t/2 ≤ t := by linarith
  obtain ⟨hi,he⟩ := (h.restrict le_rfl ht' ht'').integrated ht'
  obtain ⟨hj,hf⟩ := (h.restrict ht' ht'' le_rfl).integrated ht''
  have hj' : IntervalIntegrable (fun x => v (x+t/2)) volume 0 (t/2) := by
    simpa only [sub_self,sub_half] using hj.comp_add_right (t/2)
  have hh := intervalIntegral.integral_mono_on ht' intervalIntegrable_const (hi.add hj') hv
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_add hi hj',intervalIntegral.integral_comp_add_right,
    zero_add,add_halves,he,hf] at hh
  linarith

theorem sqrt (h : ACLine s t f v) (ht : s ≤ t)
    (hd : ContDiffOn ℝ 1 f (Icc s t)) (hp : ∀ r ∈ Icc s t, 0 < f r) :
    ACLine s t (fun r => Real.sqrt (f r)) (fun r => v r / (2 * Real.sqrt (f r))) := by
  refine ⟨?_,?_⟩
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le ht]
    exact hd.sqrt fun r hr => (hp r hr).ne'
  · filter_upwards [h.deriv,ae_restrict_mem measurableSet_Icc] with r hr hr'
    exact hr.sqrt (hp r hr').ne'

theorem exponential (s t u : ℝ) : ACLine s t (fun r => Real.exp (u*r))
    (fun r => u*Real.exp (u*r)) := by
  refine ⟨(show ContDiff ℝ 1 (fun r => Real.exp (u*r)) by
      fun_prop).contDiffOn.absolutelyContinuousOnInterval,.of_forall fun r => ?_⟩
  simpa [mul_comm] using ((hasDerivAt_id' r).const_mul u).exp

end ACLine

namespace Dwell

variable {M : Mat n} {h : ℝ} {x y : Vec n}

def gap (M : Mat n) (h : ℝ) (x : Vec n) : ℝ := quad M x - h*(∑ i, x i)^2

theorem gap_scale (M : Mat n) (h c : ℝ) (x : Vec n) :
    gap M h (c • x) = c^2 * gap M h x := by
  simp only [gap,quad_smul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  ring

theorem parallel_gap (M : Mat n) (h : ℝ) (x y : Vec n) :
    gap M h (x+y) + gap M h (y-x) = 2*(gap M h x + gap M h y) := by
  change ((x+y) ⬝ᵥ M.mulVec (x+y) - h*(∑ i, (x+y) i)^2) +
    ((y-x) ⬝ᵥ M.mulVec (y-x) - h*(∑ i, (y-x) i)^2) =
    2*((x ⬝ᵥ M.mulVec x - h*(∑ i, x i)^2) + (y ⬝ᵥ M.mulVec y - h*(∑ i, y i)^2))
  simp only [Matrix.mulVec_add,Matrix.mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

theorem gap_unit (M : Mat n) (h : ℝ) (i : Fin n) : gap M h (unit i) = M i i - h := by
  change (unit i ⬝ᵥ M.mulVec (unit i)) - h * _ = _
  rw [unit_dot,mul_unit]
  simp [unit]

end Dwell
end OpenLoop
end
