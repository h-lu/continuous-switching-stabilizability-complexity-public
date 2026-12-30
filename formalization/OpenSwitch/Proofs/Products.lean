module

public import OpenSwitch.Proofs.Period
public import OpenSwitch.Proofs.Approximation

/-!
# Finite endpoints and lower bounds

We close the word endpoints at each fixed time separately. Constrained signals
need only meet those sets at arbitrarily large times.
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

theorem Legal.of_listed (hw : Legal L .listed c w) (u : Control) : Legal L u c w := by
  cases u
  · exact hw
  · exact hw.hull

def atTime (L : Family m d) (u : Control) (c : Timing) (t : ℝ) : Set (Mat d) :=
  {X | ∃ w, Legal L u c w ∧ elapsed w = t ∧ X = endpoint w}

theorem GoodPeriod.pos (h : GoodPeriod L u c w) : 0 < elapsed w := by
  obtain ⟨_,_,_,h,_⟩ := h
  exact h.1

theorem GoodPeriod.stable (h : GoodPeriod L u c w) : Stable L u c := by
  obtain ⟨_,A,ha,_,he⟩ := h
  exact ⟨A,ha,he⟩

variable [NeZero d]

theorem Fundamental.fixed_time (hf : Fundamental A F) (hm : 0 < m)
    (ha : Admissible L u c A) (ht : 0 ≤ t) (v : Control) :
    F 0 t ∈ closure (atTime L v .free t) := by
  obtain ⟨K,hK,hL⟩ := family_bound L
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => K^2 * t^2 * Real.exp (K*t) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds hε))).exists
  obtain ⟨w,hw,he,herr⟩ := hf.approx hm ha hK hL ht hn
  exact ⟨endpoint w,⟨w,hw.of_listed v,he,rfl⟩,by rw [dist_eq_norm]; exact herr.trans_lt hn'⟩

theorem Legal.fixed_time (hm : 0 < m) (hw : Legal L u c w) (v : Control) :
    endpoint w ∈ closure (atTime L v .free (elapsed w)) := by
  obtain ⟨A,ha,hp⟩ := hw.extend hm
  obtain ⟨K,hK⟩ := ha.hasBound
  have he := ha.fundamental.word hK le_rfl hw hp
  rw [zero_add] at he
  rw [← he]
  exact ha.fundamental.fixed_time hm ha hw.nonneg v

theorem FiniteEndpoint.fixed_time {X : Mat d} (hm : 0 < m) (hx : FiniteEndpoint L u c X) :
    ∃ t : ℝ, 0 ≤ t ∧ X ∈ closure (atTime L u c t) := by
  rcases hx with ⟨w,hw,rfl⟩|⟨rfl,A,F,t,ha,hf,ht,rfl⟩
  · exact ⟨_,hw.nonneg,subset_closure ⟨w,hw,rfl,rfl⟩⟩
  · exact ⟨t,ht,hf.fixed_time hm ha ht u⟩

theorem FiniteEndpoint.free {X : Mat d} (hm : 0 < m) (hx : FiniteEndpoint L u c X)
    (v : Control) : ∃ t : ℝ, 0 ≤ t ∧ X ∈ closure (atTime L v .free t) := by
  rcases hx with ⟨w,hw,rfl⟩|⟨_,A,F,t,ha,hf,ht,rfl⟩
  · exact ⟨_,hw.nonneg,hw.fixed_time hm v⟩
  · exact ⟨t,ht,hf.fixed_time hm ha ht v⟩

theorem Fundamental.word_times (hf : Fundamental A F) (hm : 0 < m)
    (ha : Admissible L u c A) (hc : ValidClock c) :
    ∃ᶠ t : ℝ in atTop, 0 < t ∧ F 0 t ∈ closure (atTime L u c t) := by
  rcases ha.2.2 with he|hx
  · subst c
    exact ((eventually_gt_atTop 0).mono (fun _ ht => ⟨ht,hf.fixed_time hm ha ht.le u⟩)).frequently
  · obtain ⟨K,hK⟩ := ha.hasBound
    apply ((hx.cofinal ha hc).and_eventually (eventually_gt_atTop 0)).mono
    rintro t ⟨⟨w,hw,hp,rfl⟩,ht⟩
    exact ⟨ht,subset_closure ⟨w,hw,rfl,by simpa using hf.word hK le_rfl hw hp⟩⟩

theorem Legal.radius_rate (hw : Legal L u c w) (ht : 0 < elapsed w) :
    Real.log (radius (endpoint w)) / elapsed w ∈ rates L u c := by
  obtain ⟨A,ha,hr⟩ := hw.repeats ht
  exact ⟨A,_,ha,ha.fundamental,(hr.growth hw ha ha.fundamental).symm⟩

theorem Legal.optimal_le_radius (hm : 0 < m) (hw : Legal L u c w) (ht : 0 < elapsed w) :
    optimal L u c ≤ Real.log (radius (endpoint w)) / elapsed w :=
  (rates_glb hm L u c).1 (hw.radius_rate ht)

theorem Legal.optimal_le_norm (hm : 0 < m) (hw : Legal L u c w) (ht : 0 < elapsed w) :
    optimal L u c ≤ Real.log ‖endpoint w‖ / elapsed w :=
  (hw.optimal_le_radius hm ht).trans (div_le_div_of_nonneg_right
    (Real.log_le_log (radius_pos (endpoint_unit w)) (radius_le_norm _)) ht.le)

theorem endpoint_norm_pos (w : Word d) : 0 < ‖endpoint w‖ :=
  norm_pos_iff.mpr (endpoint_unit w).ne_zero

theorem atTime_bound {b : ℝ} (hb : b ∈ lowerBounds (wordRates L u c (fun X => ‖X‖)))
    (ht : 0 < t) {X : Mat d} (h : X ∈ closure (atTime L u c t)) :
    Real.exp (b*t) ≤ ‖X‖ := by
  refine closure_minimal ?_ (isClosed_le (continuous_const (y := Real.exp (b*t)))
    continuous_norm) h
  rintro _ ⟨w,hw,rfl,rfl⟩
  exact (Real.le_log_iff_exp_le (endpoint_norm_pos w)).mp
    ((le_div_iff₀ ht).mp (hb ⟨w,hw,ht,rfl⟩))

theorem norm_glb (hm : 0 < m) (L : Family m d) (u : Control) (hc : ValidClock c) :
    IsGLB (wordRates L u c (fun X => ‖X‖)) (optimal L u c) := by
  constructor
  · rintro _ ⟨w,hw,ht,rfl⟩
    exact hw.optimal_le_norm hm ht
  · intro b hb
    apply (rates_glb hm L u c).2
    rintro _ ⟨A,F,ha,hf,rfl⟩
    obtain ⟨K,hK⟩ := ha.hasBound
    refine le_limsup_of_frequently_le ?_ (hf.rate_above hK)
    apply (hf.word_times hm ha hc).mono
    rintro t ⟨ht,h⟩
    exact (le_div_iff₀ ht).mpr ((Real.le_log_iff_exp_le (hf.norm_pos hK le_rfl ht.le)).mpr
      (atTime_bound hb ht h))

theorem radius_glb (hm : 0 < m) (L : Family m d) (u : Control) (hc : ValidClock c) :
    IsGLB (wordRates L u c radius) (optimal L u c) := by
  constructor
  · rintro _ ⟨w,hw,ht,rfl⟩
    exact hw.optimal_le_radius hm ht
  · intro b hb
    apply (norm_glb hm L u hc).2
    rintro _ ⟨w,hw,ht,rfl⟩
    exact (show b ≤ Real.log (radius (endpoint w)) / elapsed w from hb ⟨w,hw,ht,rfl⟩).trans
      (div_le_div_of_nonneg_right (Real.log_le_log (radius_pos (endpoint_unit w))
        (radius_le_norm _)) ht.le)

theorem free_optimal_le (hm : 0 < m) (L : Family m d) (v u : Control) :
    optimal L v .free ≤ optimal L u .free := by
  apply (norm_glb hm L u (c := .free) trivial).2
  rintro _ ⟨w,hw,ht,rfl⟩
  exact (le_div_iff₀ ht).mpr ((Real.le_log_iff_exp_le (endpoint_norm_pos w)).mpr
    (atTime_bound (norm_glb hm L v (c := .free) trivial).1 ht (hw.fixed_time hm v)))

theorem free_optimal (hm : 0 < m) (L : Family m d) (v u : Control) :
    optimal L v .free = optimal L u .free :=
  le_antisymm (free_optimal_le hm L v u) (free_optimal_le hm L u v)


theorem Legal.norm_stable (hw : Legal L u c w) (ht : 0 < elapsed w)
    (h : ‖endpoint w‖ < 1) : Stable L u c :=
  ((hw.period_iff ht).mpr ((radius_le_norm _).trans_lt h)).stable

theorem Attractive.norm_word (hm : 0 < m) (ha : Admissible L u c A)
    (hc : ValidClock c) (h : Attractive A) :
    ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ ‖endpoint w‖ < 1 := by
  have ht := (h.tendsto_zero ha.fundamental).norm
  rw [norm_zero] at ht
  obtain ⟨t,⟨ht',hx⟩,hsmall⟩ := ((ha.fundamental.word_times hm ha hc).and_eventually
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  obtain ⟨_,h',w,hw,rfl,rfl⟩ := mem_closure_iff.mp hx {X | ‖X‖ < 1}
    (isOpen_lt continuous_norm continuous_const) hsmall
  exact ⟨w,hw,ht',h'⟩

theorem stable_iff_norm (hm : 0 < m) (hc : ValidClock c) :
    Stable L u c ↔ ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ ‖endpoint w‖ < 1 := by
  constructor
  · rintro ⟨A,ha,he⟩
    exact he.attractive.norm_word hm ha hc
  · rintro ⟨w,hw,ht,h⟩
    exact hw.norm_stable ht h

theorem stable_iff_optimal (hm : 0 < m) (hc : ValidClock c) :
    Stable L u c ↔ optimal L u c < 0 := by
  refine ⟨Stable.optimal_neg hm,fun h => ?_⟩
  obtain ⟨_,⟨w,hw,ht,rfl⟩,_,h'⟩ := (norm_glb hm L u hc).exists_between h
  exact hw.norm_stable ht ((log_rate_neg (endpoint_norm_pos _) ht).mp h')

theorem stable_iff_radius (hm : 0 < m) (hc : ValidClock c) :
    Stable L u c ↔ ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ radius (endpoint w) < 1 := by
  constructor
  · intro h
    obtain ⟨w,hw,ht,h'⟩ := (stable_iff_norm hm hc).mp h
    exact ⟨w,hw,ht,(radius_le_norm _).trans_lt h'⟩
  · rintro ⟨w,hw,ht,h⟩
    exact ((hw.period_iff ht).mpr h).stable

theorem stable_iff_period (hm : 0 < m) (hc : ValidClock c) :
    Stable L u c ↔ ∃ w, GoodPeriod L u c w := by
  constructor
  · intro h
    obtain ⟨w,hw,ht,h'⟩ := (stable_iff_radius hm hc).mp h
    exact ⟨w,(hw.period_iff ht).mpr h'⟩
  · rintro ⟨w,h⟩
    exact h.stable

theorem stable_iff_uniform (hm : 0 < m) (hc : ValidClock c) :
    Stable L u c ↔ ∃ A, Admissible L u c A ∧ Uniform A := by
  constructor
  · intro h
    obtain ⟨w,hw,A,ha,hr,he⟩ := (stable_iff_period hm hc).mp h
    exact ⟨A,ha,(hr.test hw ha).1.mp he⟩
  · rintro ⟨A,ha,hu⟩
    exact ⟨A,ha,hu.exponential⟩

theorem stable_iff_attractive (hm : 0 < m) (hc : ValidClock c) :
    Stable L u c ↔ ∃ A, Admissible L u c A ∧ Attractive A := by
  constructor
  · rintro ⟨A,ha,he⟩
    exact ⟨A,ha,he.attractive⟩
  · rintro ⟨A,ha,h⟩
    exact (stable_iff_norm hm hc).mpr (h.norm_word hm ha hc)

theorem free_stable (hm : 0 < m) (L : Family m d) (v u : Control) :
    Stable L v .free ↔ Stable L u .free := by
  rw [stable_iff_optimal (c := .free) hm trivial,stable_iff_optimal (c := .free) hm trivial,free_optimal hm L v u]

end OpenLoop
end
