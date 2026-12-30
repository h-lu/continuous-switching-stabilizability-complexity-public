module

public import OpenSwitch.Proofs.BitGap
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
A root forces a sign change or an endpoint zero for a derivative of some order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


open Polynomial
def crosses (x y : ℝ) := x ≠ y ∧ (x ≤ 0 ∧ 0 ≤ y ∨ y ≤ 0 ∧ 0 ≤ x)

variable {x y z : ℝ} {p : Uni}
theorem crosses_unscale {a : ℝ} (ha : 0 < a) (h : crosses (x*a) (y*a)) :
    crosses x y := by
  unfold crosses at *
  have he (t : ℝ) : t*a ≤ 0 ↔ t ≤ 0 := by simpa using (mul_le_mul_iff_left₀ ha (b:=t) (c:=0))
  simpa only [ne_eq,mul_left_inj' ha.ne',he,
    mul_nonneg_iff_of_pos_right ha] using h

theorem crosses_root (h : crosses (p.eval x) (p.eval y)) (hxy : x ≤ y) :
    p ≠ 0 ∧ ∃ t ∈ Icc x y, p.eval t = 0 := by
  refine ⟨fun e => h.1 (by rw [e,eval_zero,eval_zero]),?_⟩
  rcases h.2 with he|he
  · exact intermediate_value_Icc hxy p.continuousOn he
  · exact intermediate_value_Icc' hxy p.continuousOn he

theorem sign_or_derivative (hxy : x < y) (hz : z ∈ Icc x y) (he : p.eval z = 0) :
    crosses (p.eval x) (p.eval y) ∨
      ∃ t ∈ Icc x y, p.derivative.eval t = 0 := by
  by_cases hh : ∃ t ∈ Icc x y, p.derivative.eval t = 0
  · exact .inr hh
  left
  push Not at hh
  have hx := left_mem_Icc.mpr hxy.le
  have hy := right_mem_Icc.mpr hxy.le
  rcases lt_or_gt_of_ne (hh x hx) with hl|hl
  · have hd : StrictAntiOn (fun t => p.eval t) (Icc x y) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) p.continuousOn
      intro t ht
      obtain ⟨ht₁,ht₂⟩ := interior_subset ht
      rw [Polynomial.deriv]
      by_contra! h
      obtain ⟨u,⟨hu,hut⟩,h₀⟩ := intermediate_value_Icc ht₁ p.derivative.continuousOn ⟨hl.le,h⟩
      exact hh u ⟨hu,hut.trans ht₂⟩ h₀
    exact ⟨(hd hx hy hxy).ne',.inr ⟨(hd.antitoneOn hz hy hz.2).trans_eq he,
      he.symm.trans_le (hd.antitoneOn hx hz hz.1)⟩⟩
  · have hd : StrictMonoOn (fun t => p.eval t) (Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.continuousOn
      intro t ht
      obtain ⟨ht₁,ht₂⟩ := interior_subset ht
      rw [Polynomial.deriv]
      by_contra! h
      obtain ⟨u,⟨hu,hut⟩,h₀⟩ := intermediate_value_Icc' ht₁ p.derivative.continuousOn ⟨h,hl.le⟩
      exact hh u ⟨hu,hut.trans ht₂⟩ h₀
    exact ⟨(hd hx hy hxy).ne,.inl ⟨(hd.monotoneOn hx hz hz.1).trans_eq he,
      he.symm.trans_le (hd.monotoneOn hz hy hz.2)⟩⟩

theorem deriv_root (hp : p ≠ 0) (he : p.eval z = 0) : p.derivative ≠ 0 := by
  intro h
  have hh := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)
  rw [hh,eval_C] at he
  exact hp (hh.trans (by rw [he,map_zero]))

theorem root_crossing (hp : p ≠ 0) (hd : p.natDegree ≤ d)
    (hxy : x < y) (hz : z ∈ Icc x y) (he : p.eval z = 0) :
    ∃ k ≤ d, crosses ((taylor x p).coeff k) ((taylor y p).coeff k) := by
  induction d generalizing p z with
  | zero => exact (deriv_root hp he (derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero hd))).elim
  | succ d ih =>
    rcases sign_or_derivative hxy hz he with h|⟨u,hu,he'⟩
    · exact ⟨0,Nat.zero_le _,by simpa only [taylor_coeff_zero]⟩
    · obtain ⟨k,hk,hc⟩ := ih (deriv_root hp he)
        ((natDegree_derivative_le p).trans (by omega)) hu he'
      rw [taylor_derivative,taylor_derivative,coeff_derivative,coeff_derivative] at hc
      exact ⟨k+1,Nat.succ_le_succ hk,crosses_unscale (by positivity) hc⟩

end Decision
end OpenLoop
end
