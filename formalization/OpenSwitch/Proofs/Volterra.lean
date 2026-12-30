module

public import OpenSwitch.Proofs.Estimates

/-!
# Evolution for bounded measurable matrix signals

Volterra series on an arbitrary compact interval, bounded by the
corresponding terms of the scalar exponential. The series defines a
single trajectory on the whole half-line.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {A : Signal d} {K s t : ℝ}

theorem Coeff.integrable (ha : Coeff A K) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable A volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (ha.meas.mono_set ((Icc_subset_Ici_iff hst).mpr hs)).aestronglyMeasurable K
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using ha.bound x (hs.trans hx.1)

/-- Iterated integrals in chronological order. -/
def volterra (A : Signal d) (s : ℝ) : ℕ → Signal d
  | 0 => fun _ => 1
  | n+1 => fun t => ∫ r in s..t, A r * volterra A s n r

def evolution (A : Signal d) (s : ℝ) : Signal d :=
  fun t => ∑' n, volterra A s n t

theorem Coeff.continuous_volterra (ha : Coeff A K) (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    ContinuousOn (volterra A s n) (uIcc s t) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact intervalIntegral.continuousOn_primitive_interval'
      ((ha.integrable hs hst).mul_continuousOn ih) left_mem_uIcc

variable [NeZero d]

theorem Coeff.volterra_bound (ha : Coeff A K) (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    ‖volterra A s n t‖ ≤ (K * (t - s))^n / n.factorial := by
  induction n generalizing t with
  | zero => simp [volterra]
  | succ n ih =>
    rw [volterra]
    calc
      _ ≤ ∫ r in s..t, K * ((K * (r - s))^n / (n.factorial : ℝ)) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hst
        · refine Eventually.of_forall fun r hr => (norm_mul_le _ _).trans ?_
          exact mul_le_mul (ha.bound r (hs.trans hr.1.le)) (ih hr.1.le) (norm_nonneg _) ha.nonneg
        · exact (show Continuous fun r : ℝ => K * ((K * (r - s))^n / (n.factorial : ℝ))
            from ((continuous_const.mul ((continuous_const.mul
              (continuous_id.sub continuous_const)).pow n |>.div_const _)))).intervalIntegrable _ _
      _ = _ := by
        simp_rw [mul_pow K]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun r => r^n) s,
          integral_pow, sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero,
          pow_succ K, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div]
        ring

theorem Coeff.summable_volterra (ha : Coeff A K) (hs : 0 ≤ s) (hst : s ≤ t) :
    Summable fun n => volterra A s n t :=
  Summable.of_norm_bounded (NormedSpace.expSeries_div_summable (K * (t-s)))
    (ha.volterra_bound hs hst)

theorem Coeff.uniform_volterra (ha : Coeff A K) (hs : 0 ≤ s) (hst : s ≤ t)
    (n : ℕ) (r : ℝ) (hr : r ∈ uIcc s t) :
    ‖volterra A s n r‖ ≤ (K * (t - s))^n / n.factorial := by
  rw [uIcc_of_le hst] at hr
  refine (ha.volterra_bound hs hr.1 n).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (mul_nonneg ha.nonneg (sub_nonneg.mpr hr.1))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 _) ha.nonneg) _

theorem Coeff.continuous_evolution (ha : Coeff A K) (hs : 0 ≤ s) (hst : s ≤ t) :
    ContinuousOn (evolution A s) (uIcc s t) :=
  continuousOn_tsum (ha.continuous_volterra hs hst)
    (NormedSpace.expSeries_div_summable (K * (t-s))) (ha.uniform_volterra hs hst)

theorem Coeff.evolution_integral (ha : Coeff A K) (hs : 0 ≤ s) (hst : s ≤ t) :
    evolution A s t = 1 + ∫ r in s..t, A r * evolution A s r := by
  have h := ha.summable_volterra hs hst
  unfold evolution
  rw [h.tsum_eq_zero_add]
  congr 1
  change ∑' n, ∫ r in s..t, A r * volterra A s n r = _
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n r => A r * volterra A s n r)
    (fun n _ => K * ((K * (t-s)) ^ n / (n.factorial : ℝ))) ?_ ?_ ?_ ?_ ?_).tsum_eq
  · intro n
    exact ((ha.integrable hs hst).mul_continuousOn
      (ha.continuous_volterra hs hst n)).def'.aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun r hr => (norm_mul_le _ _).trans ?_
    have hr' := uIoc_subset_uIcc hr
    apply mul_le_mul _ (ha.uniform_volterra hs hst n r hr') (norm_nonneg _) ha.nonneg
    rw [uIcc_of_le hst] at hr'
    exact ha.bound r (hs.trans hr'.1)
  · exact Eventually.of_forall fun _ _ =>
      (NormedSpace.expSeries_div_summable (K * (t-s))).mul_left K
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le hst] at hr
    exact (ha.summable_volterra hs hr.1.le).hasSum.mul_left (A r)

theorem Coeff.evolution_self (ha : Coeff A K) (hs : 0 ≤ s) :
    evolution A s s = 1 := by rw [ha.evolution_integral hs le_rfl]; simp

/-- Evolution on a single interval. -/
def MatrixOn (A F : Signal d) (s t : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval F s t ∧
    ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt F (A r * F r) r

theorem Coeff.evolution_on (ha : Coeff A K) (hs : 0 ≤ s) (hst : s ≤ t) :
    MatrixOn A (evolution A s) s t := by
  have hc := ha.continuous_evolution hs hst
  have hi := (ha.integrable hs hst).mul_continuousOn hc
  constructor
  · obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
    let C := K * |M|
    have hC : 0 ≤ C := mul_nonneg ha.nonneg (abs_nonneg M)
    suffices LipschitzOnWith ⟨C,hC⟩ (evolution A s) (uIcc s t) from
      this.absolutelyContinuousOnInterval
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx' : s ≤ x := (uIcc_of_le hst ▸ hx : x ∈ Icc s t).1
    have hy' : s ≤ y := (uIcc_of_le hst ▸ hy : y ∈ Icc s t).1
    rw [dist_eq_norm, ha.evolution_integral hs hx', ha.evolution_integral hs hy',
      add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (hi.mono_set (uIcc_subset_uIcc_iff_mem.mpr ⟨left_mem_uIcc,hx⟩))
        (hi.mono_set (uIcc_subset_uIcc_iff_mem.mpr ⟨left_mem_uIcc,hy⟩)), Real.dist_eq]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have hr' := (uIcc_subset_uIcc_iff_mem.mpr ⟨hy,hx⟩) (uIoc_subset_uIcc hr)
    have hrs : s ≤ r := (uIcc_of_le hst ▸ hr' : r ∈ Icc s t).1
    exact (norm_mul_le _ _).trans (mul_le_mul (ha.bound r (hs.trans hrs))
      ((hM r hr').trans (le_abs_self M)) (norm_nonneg _) ha.nonneg)
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with r hr h
    have h₀ := (hr (by rw [uIcc_of_le hst]; exact Ioo_subset_Icc_self h) s left_mem_uIcc).const_add
      (1 : Mat d)
    apply h₀.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds h.1 h.2] with x hx using ha.evolution_integral hs hx.1

end OpenLoop
end
