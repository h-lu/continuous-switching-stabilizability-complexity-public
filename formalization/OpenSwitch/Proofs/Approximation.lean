module

public import OpenSwitch.Proofs.Averages

/-!
# Fixed-time approximation by listed words

Both signals have the same first integral on each subinterval. Estimating
the second-order remainders and summing the product errors gives (2.2).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable [NeZero d] {A : Signal d} {F : ℝ → Signal d} {L : Family m d} {w : Word d}
  {u : Control} {c : Timing} {s t r K : ℝ}

theorem Fundamental.continuous (hf : Fundamental A F) (ha : Coeff A K)
    (hs : 0 ≤ s) (hst : s ≤ t) : ContinuousOn (F s) (uIcc s t) := by
  refine (ha.continuous_evolution hs hst).congr ?_
  rw [uIcc_of_le hst]
  exact fun _ h => hf.eq ha.fundamental hs h.1

theorem Fundamental.increment (hf : Fundamental A F) (ha : Coeff A K)
    (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) :
    ‖F s r - 1‖ ≤ K * Real.exp (K*(t-s)) * (r-s) := by
  rw [hf.integral ha hs hsr, add_sub_cancel_left]
  rw [← abs_of_nonneg (sub_nonneg.mpr hsr)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hsr] at hx
  refine (norm_mul_le _ _).trans (mul_le_mul (ha.bound x (hs.trans hx.1.le))
    ((hf.bounds ha hs hx.1.le).2.trans ?_) (norm_nonneg _) ha.nonneg)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hx.2.trans hrt) s) ha.nonneg)

theorem Fundamental.remainder (hf : Fundamental A F) (ha : Coeff A K)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖F s t - (1 + ∫ r in s..t, A r)‖ ≤ K^2 * (t-s)^2 * Real.exp (K*(t-s)) / 2 := by
  have hi := ha.integrable hs hst
  rw [hf.integral ha hs hst, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hi.mul_continuousOn (hf.continuous ha hs hst)) hi]
  calc
    _ ≤ ∫ r in s..t, (K^2 * Real.exp (K*(t-s))) * (r-s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hst
        (Eventually.of_forall fun r hr => ?_)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      rw [show A r * F s r - A r = A r * (F s r - 1) by rw [mul_sub,mul_one]]
      refine (norm_mul_le _ _).trans ((mul_le_mul (ha.bound r (hs.trans hr.1.le))
        (hf.increment ha hs hr.1.le hr.2) (norm_nonneg _) ha.nonneg).trans_eq ?_)
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x => x) s, integral_id]
      ring

theorem Legal.endpoint_bounds (hm : 0 < m) (hw : Legal L u c w)
    (hK : 0 ≤ K) (hl : ∀ i, ‖L i‖ ≤ K) :
    Real.exp (-K * elapsed w) ≤ ‖endpoint w‖ ∧
      ‖endpoint w‖ ≤ Real.exp (K * elapsed w) := by
  obtain ⟨A,ha,hp⟩ := hw.extend hm
  have hb := ha.coeff hK hl
  rw [← ha.fundamental.word hb le_rfl hw hp]
  simpa only [add_sub_cancel_left] using ha.fundamental.bounds hb
    (show (0:ℝ) ≤ 0 from le_rfl) (le_add_of_nonneg_right hw.nonneg)

theorem Legal.remainder (hm : 0 < m) (hw : Legal L u c w)
    (hK : 0 ≤ K) (hl : ∀ i, ‖L i‖ ≤ K) :
    ‖endpoint w - (1 + firstOrder w)‖ ≤ K^2 * (elapsed w)^2 * Real.exp (K*elapsed w) / 2 := by
  obtain ⟨A,ha,hp⟩ := hw.extend hm
  have hb := ha.coeff hK hl
  rw [← ha.fundamental.word hb le_rfl hw hp, ← hp.integral hb le_rfl hw]
  simpa only [add_sub_cancel_left] using ha.fundamental.remainder hb
    (show (0:ℝ) ≤ 0 from le_rfl) (le_add_of_nonneg_right hw.nonneg)

theorem Fundamental.replace_step (hf : Fundamental A F) (hm : 0 < m)
    (hA : Admissible L u c A) (hK : 0 ≤ K) (hl : ∀ i, ‖L i‖ ≤ K)
    (hs : 0 ≤ s) (hst : s < t) :
    ∃ w, Legal L .listed .free w ∧ elapsed w = t-s ∧
      ‖F s t - endpoint w‖ ≤ K^2 * (t-s)^2 * Real.exp (K*(t-s)) := by
  obtain ⟨w,hw,ht,he⟩ := hA.replace_integral hs hst
  refine ⟨w,hw,ht,?_⟩
  have h := hw.remainder hm hK hl
  rw [ht, he] at h
  have he' := norm_sub_le_of_le (hf.remainder (hA.coeff hK hl) hs hst.le) h
  rwa [sub_sub_sub_cancel_right, add_halves] at he'

omit [NeZero d] in
theorem product_error {B C X Y : Mat d} {b c x y : ℝ}
    (hbc : ‖B-C‖ ≤ b) (hx : ‖X‖ ≤ x) (hc : ‖C‖ ≤ c) (hxy : ‖X-Y‖ ≤ y) :
    ‖B*X - C*Y‖ ≤ b*x + c*y := by
  rw [show B*X - C*Y = (B-C)*X + C*(X-Y) by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hbc hx (norm_nonneg _) ((norm_nonneg _).trans hbc)))
    ((norm_mul_le _ _).trans (mul_le_mul hc hxy (norm_nonneg _) ((norm_nonneg _).trans hc))))

theorem Fundamental.replace_steps (hf : Fundamental A F) (hm : 0 < m)
    (hA : Admissible L u c A) (hK : 0 ≤ K) (hl : ∀ i, ‖L i‖ ≤ K)
    {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    ∃ w, Legal L .listed .free w ∧ elapsed w = n * δ ∧
      ‖F 0 (n * δ) - endpoint w‖ ≤ n * (K^2 * δ^2) * Real.exp (K*(n * δ)) := by
  have hb := hA.coeff hK hl
  induction n with
  | zero => exact ⟨[], by simp [hf.self (show (0:ℝ) ≤ 0 from le_rfl)]⟩
  | succ n ih =>
    obtain ⟨w,hw,ht,he⟩ := ih
    have hs : 0 ≤ (n:ℝ) * δ := by positivity
    have hst := lt_add_of_pos_right ((n:ℝ) * δ) hd
    obtain ⟨v,hv,ht',he'⟩ := hf.replace_step hm hA hK hl hs hst
    rw [add_sub_cancel_left] at ht' he'
    refine ⟨w ++ v, legal_append.mpr ⟨hw,hv⟩, by simp [ht,ht',add_mul], ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, endpoint_append, hf.comp le_rfl hs hst.le]
    have h₁ := (hf.bounds hb le_rfl hs).2
    rw [sub_zero] at h₁
    have h₂ := (hv.endpoint_bounds hm hK hl).2
    rw [ht'] at h₂
    refine (product_error he' h₁ h₂ he).trans_eq ?_
    rw [mul_add K ((n:ℝ)*δ), Real.exp_add]
    ring

theorem Fundamental.approx (hf : Fundamental A F) (hm : 0 < m)
    (hA : Admissible L u c A) (hK : 0 ≤ K) (hl : ∀ i, ‖L i‖ ≤ K)
    {T : ℝ} (ht : 0 ≤ T) {N : ℕ} (hn : 0 < N) :
    ∃ w, Legal L .listed .free w ∧ elapsed w = T ∧
      ‖F 0 T - endpoint w‖ ≤ K^2 * T^2 * Real.exp (K*T) / N := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨[], by simp [hf.self (show (0:ℝ) ≤ 0 from le_rfl)]⟩
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  obtain ⟨w,hw,ht',he⟩ := hf.replace_steps hm hA hK hl (div_pos ht hn') N
  rw [mul_div_cancel₀ _ hn'.ne'] at ht' he
  refine ⟨w,hw,ht',he.trans_eq ?_⟩
  field_simp

end OpenLoop
end
