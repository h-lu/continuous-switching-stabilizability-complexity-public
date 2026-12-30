module

public import OpenSwitch.Proofs.Approximation
public import OpenSwitch.Proofs.Cuts

/-! A dimension-independent Taylor estimate on vectors in the maximum norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {A : Signal d} {F : ℝ → Signal d} {K T : ℝ} {v : Vec d}

theorem exp_small {t : ℝ} (ht : 2*t ≤ 1/16) : Real.exp (2*t) ≤ 16/15 := by
  have hl : (15:ℝ)/16 ≤ Real.exp (-(2*t)) := by
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hl
  norm_num at hl
  exact hl

theorem Fundamental.sup_small (hf : Fundamental A F)
    (ht : 2*T ≤ 1/16) (hv : ‖v‖ ≤ 5/4)
    (hA : ∀ r, 0 ≤ r → ∀ x : Vec d, ‖(A r).mulVec x‖ ≤ 2 * ‖x‖)
    {t : ℝ} (ht₀ : 0 ≤ t) (htT : t ≤ T) : ‖(F 0 t).mulVec v‖ ≤ 3/2 := by
  obtain ⟨x,hx,hx₀⟩ := (hf 0 le_rfl).1 v
  have h : StateOn A x 0 t := hx t ht₀
  have hd : ∀ᵐ r ∂volume.restrict (Icc 0 t),
      ∃ w, HasDerivAt x w r ∧ ‖w‖ ≤ 2 * ‖x r‖ := by
    filter_upwards [h.2,ae_restrict_mem measurableSet_Icc] with r hr hr'
    exact ⟨_,hr,hA _ hr'.1 _⟩
  have hl := (ac_norm_bounds ht₀ h.1 hd).2
  rw [(hf 0 le_rfl).2.2 _ ht₀ x hx,hx₀,sub_zero] at hl
  exact hl.trans ((mul_le_mul (exp_small (by linarith : 2*t ≤ 1/16)) hv
    (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem act_integral {M : Signal d} (hi : IntervalIntegrable M volume 0 T) (x : Vec d) :
    (∫ r in (0:ℝ)..T, M r).mulVec x = ∫ r in (0:ℝ)..T, (M r).mulVec x :=
  ((act x).intervalIntegral_comp_comm hi).symm

variable [NeZero d]

theorem Fundamental.sup_increment (hf : Fundamental A F) (ha : Coeff A K)
    (ht : 2*T ≤ 1/16) (hv : ‖v‖ ≤ 5/4)
    (hA : ∀ r, 0 ≤ r → ∀ x : Vec d, ‖(A r).mulVec x‖ ≤ 2 * ‖x‖)
    {t : ℝ} (ht₀ : 0 ≤ t) (htT : t ≤ T) : ‖(F 0 t).mulVec v - v‖ ≤ 3*T := by
  rw [hf.integral ha le_rfl ht₀,Matrix.add_mulVec,Matrix.one_mulVec,add_sub_cancel_left,
    act_integral ((ha.integrable le_rfl ht₀).mul_continuousOn (hf.continuous ha le_rfl ht₀))]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3) ?_) ?_
  · intro r hr
    rw [uIoc_of_le ht₀] at hr
    rw [← Matrix.mulVec_mulVec]
    exact (hA r hr.1.le _).trans (by linarith only [hf.sup_small ht hv hA hr.1.le (hr.2.trans htT)])
  · rw [sub_zero,abs_of_nonneg ht₀]
    linarith

theorem Fundamental.sup_error (hf : Fundamental A F) (ha : Coeff A K)
    (ht₀ : 0 ≤ T) (ht : 2*T ≤ 1/16) (hv : ‖v‖ ≤ 5/4)
    (hA : ∀ r, 0 ≤ r → ∀ x : Vec d, ‖(A r).mulVec x‖ ≤ 2 * ‖x‖) :
    ‖(F 0 T - (1 + ∫ r in (0:ℝ)..T, A r)).mulVec v‖ ≤ 6*T^2 := by
  have hi := ha.integrable le_rfl ht₀
  have hi' := hi.mul_continuousOn (hf.continuous ha le_rfl ht₀)
  rw [hf.integral ha le_rfl ht₀,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub hi' hi,
    act_integral (hi'.sub hi)]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 6*T) ?_) ?_
  · intro r hr
    rw [uIoc_of_le ht₀] at hr
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_sub]
    exact (hA r hr.1.le _).trans (by linarith only [hf.sup_increment ha ht hv hA hr.1.le hr.2])
  · rw [sub_zero,abs_of_nonneg ht₀]
    exact le_of_eq (by ring)

theorem Legal.sup_contract {m : ℕ} {L : Family m d} {c : Timing} {w : Word d}
    (hw : Legal L .listed c w) (ht₀ : 0 < elapsed w) (ht : 2*elapsed w ≤ 1/16)
    (hv : ‖v‖ ≤ 5/4) (hA : ∀ i, ∀ x : Vec d, ‖(L i).mulVec x‖ ≤ 2 * ‖x‖)
    (hd : ∀ i, (firstOrder w).mulVec v i ≤ -8 * (elapsed w)^2) :
    ∀ i, (endpoint w).mulVec v i < v i := by
  obtain ⟨A,ha,hr⟩ := hw.repeats ht₀
  have hp : Plays A 0 w := by simpa using hr.2 0
  obtain ⟨K,hK⟩ := ha.hasBound
  have hl := ha.fundamental.sup_error hK ht₀.le ht hv (by
    intro r h
    obtain ⟨i,hi⟩ := ha.2.1 r h
    rw [hi]
    exact hA _)
  have he := ha.fundamental.word hK le_rfl hw hp
  have hf := hp.integral hK le_rfl hw
  rw [zero_add] at he hf
  rw [he,hf,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.one_mulVec] at hl
  intro i
  have hi := (norm_le_pi_norm _ i).trans hl
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] at hi
  linarith only [(le_abs_self _).trans hi,hd i,sq_pos_of_pos ht₀]

end OpenLoop
end
