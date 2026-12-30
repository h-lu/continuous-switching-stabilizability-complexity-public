module

public import OpenSwitch.Proofs.Cuts
public import OpenSwitch.Proofs.Radius

/-!
# Growth on the nonnegative half-line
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

theorem log_rate_neg {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.log x / t < 0 ↔ x < 1 := by
  rw [div_lt_iff₀ ht, zero_mul, Real.log_lt_iff_lt_exp hx, Real.exp_zero]

theorem Uniform.exponential (hu : Uniform A) : Exponential A := by
  obtain ⟨has,C,γ,hC,hγ,h⟩ := hu
  exact ⟨has _ le_rfl,C,γ,hC,hγ,fun x hx t ht => by simpa using h 0 le_rfl x hx t ht⟩

theorem Exponential.attractive (he : Exponential A) : Attractive A := by
  obtain ⟨has,C,γ,hC,hγ,h⟩ := he
  refine ⟨has, fun x hx => ?_⟩
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-γ*t) * length₂ (x 0)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul C).mul_const
        (length₂ (x 0))
  have hlen : Tendsto (fun t => euclid d (x t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [euclid_norm]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall (fun i => length_nonneg _)) ((eventually_ge_atTop 0).mono (h x hx))
  simpa [Function.comp_def] using ((euclid d).symm.continuous.tendsto 0).comp hlen

theorem Attractive.tendsto_zero (ha : Attractive A) (hf : Fundamental A F) :
    Tendsto (F 0) atTop (𝓝 0) := by
  have hcols (i : Fin d) : Tendsto (fun t => (F 0 t).col i) atTop (𝓝 0) := by
    obtain ⟨x,hx,hv⟩ := ha.1 (Pi.single i 1)
    apply (ha.2 x hx).congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(hf 0 le_rfl).2.2 t ht x hx, hv, Matrix.mulVec_single_one]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_pi_nhds.mp (hcols j) i

variable [NeZero d]

theorem Fundamental.rate_bounds (hf : Fundamental A F) (ha : Coeff A K) (ht : 0 < t) :
    -K ≤ Real.log ‖F 0 t‖ / t ∧ Real.log ‖F 0 t‖ / t ≤ K := by
  have hpos := hf.norm_pos ha le_rfl ht.le
  rw [le_div_iff₀ ht, div_le_iff₀ ht, Real.le_log_iff_exp_le hpos, Real.log_le_iff_le_exp hpos]
  simpa using hf.bounds ha le_rfl ht.le

theorem Fundamental.rate_above (hf : Fundamental A F) (ha : Coeff A K) :
    IsBoundedUnder (· ≤ ·) atTop (fun t => Real.log ‖F 0 t‖ / t) :=
  isBoundedUnder_of_eventually_le (a := K)
    ((eventually_gt_atTop 0).mono (fun _ ht => (hf.rate_bounds ha ht).2))

theorem Fundamental.rate_below (hf : Fundamental A F) (ha : Coeff A K) :
    IsBoundedUnder (· ≥ ·) atTop (fun t => Real.log ‖F 0 t‖ / t) :=
  isBoundedUnder_of_eventually_ge (a := -K)
    ((eventually_gt_atTop 0).mono (fun _ ht => (hf.rate_bounds ha ht).1))

theorem Fundamental.growth_bounds (hf : Fundamental A F) (ha : Coeff A K) :
    -K ≤ growth F ∧ growth F ≤ K := by
  exact ⟨le_limsup_of_frequently_le
      ((eventually_gt_atTop 0).mono (fun _ ht => (hf.rate_bounds ha ht).1)).frequently
      (hf.rate_above ha),
    limsup_le_of_le (hf.rate_below ha).isCoboundedUnder_le
      ((eventually_gt_atTop 0).mono (fun _ ht => (hf.rate_bounds ha ht).2))⟩

theorem Fundamental.growth_le (hf : Fundamental A F) (ha : Coeff A K)
    {C b : ℝ} (hC : 0 < C) (h : ∀ᶠ t : ℝ in atTop, ‖F 0 t‖ ≤ C * Real.exp (b*t)) :
    growth F ≤ b := by
  apply (limsup_le_iff (hf.rate_below ha).isCoboundedUnder_le (hf.rate_above ha)).mpr
  intro c hc
  have hlim : Tendsto (fun t : ℝ => Real.log C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [h,eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds (sub_pos.mpr hc))]
    with t ht ht' hlog
  have hpos := hf.norm_pos ha le_rfl ht'.le
  rw [div_lt_iff₀ ht', Real.log_lt_iff_lt_exp hpos]
  refine ht.trans_lt ?_
  rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_lt_exp]
  have h' := (div_lt_iff₀ ht').mp (show Real.log C / t < c - b from hlog)
  linarith

theorem Exponential.growth_neg (he : Exponential A) (hf : Fundamental A F) (ha : Coeff A K) :
    growth F < 0 := by
  obtain ⟨has,C,γ,hC,hγ,h⟩ := he
  refine lt_of_le_of_lt (hf.growth_le ha (b := -γ) hC ?_) (neg_lt_zero.mpr hγ)
  filter_upwards [eventually_ge_atTop 0] with t ht
  apply opNorm_le_of_length (by positivity)
  intro v
  obtain ⟨x,hx,hv⟩ := has v
  have he := h x hx t ht
  rw [(hf 0 le_rfl).2.2 t ht x hx, hv] at he
  exact he

theorem rates_glb (hm : 0 < m) (L : Family m d) (u : Control) (c : Timing) :
    IsGLB (rates L u c) (optimal L u c) := by
  refine isGLB_csInf (rates_nonempty hm L u c) ?_
  obtain ⟨K,hK,hL⟩ := family_bound L
  refine ⟨-K,?_⟩
  rintro _ ⟨A,F,ha,hf,rfl⟩
  exact (hf.growth_bounds (ha.coeff hK hL)).1

theorem Stable.optimal_neg (hm : 0 < m) (h : Stable L u c) : optimal L u c < 0 := by
  obtain ⟨A,ha,he⟩ := h
  obtain ⟨K,hK⟩ := ha.hasBound
  exact lt_of_le_of_lt ((rates_glb hm L u c).1 ⟨A,evolution A,ha,ha.fundamental,rfl⟩)
    (he.growth_neg ha.fundamental hK)

end OpenLoop
end
