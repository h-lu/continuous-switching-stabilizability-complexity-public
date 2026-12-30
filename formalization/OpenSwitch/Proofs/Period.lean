module

public import OpenSwitch.Proofs.Growth

/-!
# A single repeated word

Growth on whole periods gives a lower bound. For an arbitrary observation interval
the two incomplete periods contribute a constant independent of both endpoints.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {A : Signal d} {F : ℝ → Signal d} {L : Family m d} {w v : Word d}
  {u : Control} {c : Timing} {K s t : ℝ}

def Step (F : ℝ → Signal d) (T : ℝ) (B : Mat d) : Prop :=
  ∀ n : ℕ, F (n*T) (n*T + T) = B

variable {T b : ℝ} {B : Mat d}

theorem Repeats.step (hr : Repeats w A) (hw : Legal L u c w)
    (hf : Fundamental A F) (ha : Coeff A K) : Step F (elapsed w) (endpoint w) :=
  fun n => hf.word ha (mul_nonneg (Nat.cast_nonneg n) hr.1.le) hw (hr.2 n)

theorem Step.power (hp : Step F T B) (hT : 0 < T) (hf : Fundamental A F)
    (i j : ℕ) (h : i ≤ j) :
    F (i*T) (j*T) = B ^ (j-i) := by
  induction j, h using Nat.le_induction with
  | base => rw [Nat.sub_self, pow_zero, hf.self (by positivity)]
  | succ j h ih =>
    have hle := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) hT.le
    rw [Nat.cast_succ, add_mul, one_mul, hf.comp (by positivity) hle
      (le_add_of_nonneg_right hT.le), ih, hp j, Nat.succ_sub h, pow_succ']

theorem Step.power_zero (hp : Step F T B) (hT : 0 < T) (hf : Fundamental A F) (n : ℕ) :
    F 0 (n*T) = B ^ n := by simpa using hp.power hT hf 0 n (Nat.zero_le _)

theorem period_floor (hT : 0 < T) (hs : 0 ≤ s) :
    ∃ i : ℕ, i*T ≤ s ∧ s < i*T + T := by
  refine ⟨⌊s/T⌋₊,(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hs hT.le)),?_⟩
  simpa [add_mul] using (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (s/T))

variable [NeZero d]

theorem short_bound (hf : Fundamental A F) (ha : Coeff A K) (hs : 0 ≤ s)
    (hst : s ≤ t) (h : t-s ≤ T) (b : ℝ) :
    ‖F s t‖ ≤ Real.exp ((K+|b|)*T) * Real.exp (b*(t-s)) := by
  refine (hf.bounds ha hs hst).2.trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left h (add_nonneg ha.nonneg (abs_nonneg b))
  have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs b) (sub_nonneg.mpr hst)
  linarith

theorem Step.all_bounds (hp : Step F T B) (hT : 0 < T) (hf : Fundamental A F)
    (ha : Coeff A K) (h : radius B < Real.exp (b*T)) :
    ∃ C > 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖F s t‖ ≤ C * Real.exp (b*(t-s)) := by
  rw [radius_eq] at h
  obtain ⟨D,hD,hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B h
  let M := Real.exp ((K+|b|)*T)
  have hM : 1 ≤ M := Real.one_le_exp (mul_nonneg (add_nonneg ha.nonneg (abs_nonneg _)) hT.le)
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hD' : 1 ≤ D := by simpa using hpow 0
  refine ⟨M * D * M, by positivity,?_⟩
  intro s t hs hst
  obtain ⟨i,hi,hi'⟩ := period_floor hT hs
  obtain ⟨j,hj,hj'⟩ := period_floor hT (hs.trans hst)
  by_cases hij : i+1 ≤ j
  · have hsi : s ≤ ↑(i+1)*T := by simpa [add_mul] using hi'.le
    have hik : ↑(i+1)*T ≤ j*T := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hT.le
    have hleft : ‖F s (↑(i+1)*T)‖ ≤ M * Real.exp (b*(↑(i+1)*T-s)) :=
      short_bound hf ha hs hsi (by push_cast; linarith) b
    have hright : ‖F (j*T) t‖ ≤ M * Real.exp (b*(t-j*T)) :=
      short_bound hf ha (by positivity) hj (by linarith) b
    have hmid : ‖F (↑(i+1)*T) (j*T)‖ ≤ D * Real.exp (b*(j*T-↑(i+1)*T)) := by
      rw [hp.power hT hf _ _ hij]
      refine (hpow _).trans_eq ?_
      rw [← Real.exp_nat_mul, Nat.cast_sub hij]
      congr 2
      ring
    rw [hf.comp hs (hsi.trans hik) hj, hf.comp hs hsi hik]
    calc
      _ ≤ ‖F (j*T) t‖ * (‖F (↑(i+1)*T) (j*T)‖ * ‖F s (↑(i+1)*T)‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ M * Real.exp (b*(t-j*T)) *
          (D * Real.exp (b*(j*T-↑(i+1)*T)) * (M * Real.exp (b*(↑(i+1)*T-s)))) :=
        mul_le_mul hright (mul_le_mul hmid hleft (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [show b*(t-s) = b*(t-j*T) + (b*(j*T-↑(i+1)*T) + b*(↑(i+1)*T-s)) by ring,
          Real.exp_add, Real.exp_add]
        ring
  · have hji : (j:ℝ) ≤ i := by exact_mod_cast (by omega : j ≤ i)
    have hlen : t - s ≤ T := by linarith [mul_le_mul_of_nonneg_right hji hT.le]
    exact (short_bound hf ha hs hst hlen b).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM'.le (one_le_mul_of_one_le_of_one_le
        hM hD')) (Real.exp_pos _).le)


theorem Step.growth_eq (hp : Step F T B) (hT : 0 < T) (hf : Fundamental A F)
    (ha : Coeff A K) (hB : 0 < radius B) : growth F = Real.log (radius B) / T := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    obtain ⟨C,hC,h⟩ := hp.all_bounds hT hf ha
      ((Real.log_lt_iff_lt_exp hB).mp ((div_lt_iff₀ hT).mp hb))
    exact hf.growth_le ha hC ((eventually_ge_atTop 0).mono (fun t ht => by
      simpa using h 0 t le_rfl ht))
  · refine le_limsup_of_frequently_le ?_ (hf.rate_above ha)
    rw [frequently_atTop]
    intro a
    obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (a/T))
    have hn' : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
    refine ⟨n*T, (div_le_iff₀ hT).mp ((le_max_right _ _).trans hn.le),?_⟩
    rw [hp.power_zero hT hf n]
    have hpow := radius_le_norm (B^n)
    rw [radius_pow] at hpow
    have hlog := Real.log_le_log (pow_pos hB _) hpow
    rw [Real.log_pow] at hlog
    rw [div_le_div_iff₀ hT (by positivity)]
    calc
      _ = (n * Real.log (radius B))*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog hT.le

theorem Step.uniform (hp : Step F T B) (hT : 0 < T) (hf : Fundamental A F)
    (ha : Coeff A K) (hB : 0 < radius B) (h : radius B < 1) : Uniform A := by
  obtain ⟨b,hb,hb'⟩ := exists_between ((log_rate_neg hB hT).mpr h)
  obtain ⟨C,hC,hbound⟩ := hp.all_bounds hT hf ha
    ((Real.log_lt_iff_lt_exp hB).mp ((div_lt_iff₀ hT).mp hb))
  refine ⟨fun s hs => (hf s hs).1,C,-b,hC,neg_pos.mpr hb',?_⟩
  intro s hs x hx t ht
  rw [(hf s hs).2.2 t ht x hx,neg_neg]
  exact (length_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
    (hbound s t hs ht) (length_nonneg _))

theorem Repeats.growth (hr : Repeats w A) (hw : Legal L u c w)
    (ha : Admissible L u c A) (hf : Fundamental A F) :
    OpenLoop.growth F = Real.log (radius (endpoint w)) / elapsed w := by
  obtain ⟨K,hK⟩ := ha.hasBound
  exact (hr.step hw hf hK).growth_eq hr.1 hf hK (radius_pos (endpoint_unit w))

theorem Repeats.test (hr : Repeats w A) (hw : Legal L u c w)
    (ha : Admissible L u c A) :
    (Exponential A ↔ Uniform A) ∧ (Exponential A ↔ radius (endpoint w) < 1) := by
  obtain ⟨K,hK⟩ := ha.hasBound
  have hB := radius_pos (endpoint_unit w)
  have h₁ : Exponential A → radius (endpoint w) < 1 := by
    intro he
    have h := he.growth_neg ha.fundamental hK
    rwa [hr.growth hw ha ha.fundamental, log_rate_neg hB hr.1] at h
  have h₂ : radius (endpoint w) < 1 → Uniform A :=
    (hr.step hw ha.fundamental hK).uniform hr.1 ha.fundamental hK hB
  exact ⟨⟨h₂ ∘ h₁,Uniform.exponential⟩,⟨h₁,Uniform.exponential ∘ h₂⟩⟩

theorem GoodPeriod.radius_lt (hg : GoodPeriod L u c w) : radius (endpoint w) < 1 := by
  obtain ⟨hw,A,ha,hr,he⟩ := hg
  exact (hr.test hw ha).2.mp he

theorem Legal.period_iff (hw : Legal L u c w) (ht : 0 < elapsed w) :
    GoodPeriod L u c w ↔ radius (endpoint w) < 1 := by
  refine ⟨GoodPeriod.radius_lt,fun h => ?_⟩
  obtain ⟨A,ha,hr⟩ := hw.repeats ht
  exact ⟨hw,A,ha,hr,(hr.test hw ha).2.mpr h⟩

end OpenLoop
end
