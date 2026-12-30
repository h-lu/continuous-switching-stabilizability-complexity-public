module

public import OpenSwitch.Products.Statement
public import OpenSwitch.Proofs.Shift
public import OpenSwitch.Proofs.Verifier

/-!
# Finite products and all observation times

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Proposition 2.2, background existence and finite real rates. The bound is independent
of the coefficient function and of the interval, even inside a hold. -/
theorem transition_bounds :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c →
      (rates L u c).Nonempty ∧
      ∀ A, Admissible L u c A →
        (∃ F, Fundamental A F) ∧
        ∀ F, Fundamental A F → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
          ∀ K : ℝ, 0 ≤ K → (∀ i, ‖L i‖ ≤ K) →
            Real.exp (-K*(t-s)) ≤ ‖F s t‖ ∧ ‖F s t‖ ≤ Real.exp (K*(t-s)) := by
  intro m d hm hd L u c _
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨rates_nonempty hm L u c, fun A hA => ⟨⟨_, hA.fundamental⟩, ?_⟩⟩
  intro F hF s t hs hst K hK hL
  exact hF.bounds (hA.coeff hK hL) hs hst

/-- The fixed-time listed approximation in (2.2), for every free endpoint. -/
theorem same_time_approximation :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) A F,
    Admissible L u .free A → Fundamental A F →
    ∀ K : ℝ, 0 ≤ K → (∀ i, ‖L i‖ ≤ K) → ∀ T : ℝ, 0 ≤ T → ∀ N : ℕ, 0 < N →
      ∃ w, Legal L .listed .free w ∧ elapsed w = T ∧
        ‖F 0 T - endpoint w‖ ≤ K^2 * T^2 * Real.exp (K*T) / N := by
  intro m d hm hd L u A F ha hf K hK hL T hT N hN
  let : NeZero d := ⟨hd.ne'⟩
  exact hf.approx hm ha hK hL hT hN

/-- Proposition 2.2, the three greatest lower bounds and equality of the two free values. -/
theorem finite_products :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c →
    let r := optimal L u c
    IsGLB (rates L u c) r ∧ IsGLB (wordRates L u c (fun X => ‖X‖)) r ∧
      IsGLB (wordRates L u c radius) r ∧
      (c = .free → optimal L .listed .free = optimal L .hull .free) := by
  intro m d hm hd L u c hc
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨rates_glb hm L u c,norm_glb hm L u hc,radius_glb hm L u hc,
    fun _ => free_optimal hm L .listed .hull⟩

/-- Proposition 2.2 applied to a single legal period. The spectral test concerns the
given word itself. The decay bound on a successful repetition holds from every s. -/
theorem period_test :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c → ∀ w, Legal L u c w → 0 < elapsed w →
      (GoodPeriod L u c w ↔ radius (endpoint w) < 1) ∧
      (∃ A, Admissible L u c A ∧ Repeats w A) ∧
      ∀ A, Admissible L u c A → Repeats w A →
        (Exponential A ↔ Uniform A) ∧
        ∀ F, Fundamental A F → growth F = Real.log (radius (endpoint w)) / elapsed w := by
  intro m d _ hd L u c _ w hw ht
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨hw.period_iff ht,hw.repeats ht,fun A ha hr =>
    ⟨(hr.test hw ha).1,fun _ hf => hr.growth hw ha hf⟩⟩

/-- Existence equivalences. No assertion that every successful signal is periodic or
has a uniform bound from arbitrary starting times. -/
theorem stability_equivalences :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c →
      (Stable L u c ↔ ∃ A, Admissible L u c A ∧ Attractive A) ∧
      (Stable L u c ↔ ∃ A, Admissible L u c A ∧ Uniform A) ∧
      (Stable L u c ↔ optimal L u c < 0) ∧
      (Stable L u c ↔ ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ radius (endpoint w) < 1) ∧
      (Stable L u c ↔ ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ ‖endpoint w‖ < 1) ∧
      (Stable L u c ↔ ∃ w, GoodPeriod L u c w) := by
  intro m d hm hd L u c hc
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨stable_iff_attractive hm hc,stable_iff_uniform hm hc,stable_iff_optimal hm hc,
    stable_iff_radius hm hc,stable_iff_norm hm hc,stable_iff_period hm hc⟩

/-- Corollary 2.3. Preserving the original number of holds in a certificate matters
even for k = 1. The power used by the norm test is internal to the verifier. -/
theorem positive_search :
  ∀ u c, ValidClock c → EffectiveClock c →
    REPred (language (switching u c)) ∧
    (∀ k, REPred (language (bounded u c k))) ∧
    ∀ (m d : ℕ), 0 < m → 0 < d → ∀ L : Table m d,
      (Stable (realize L) u c ↔ ∃ w, Certificate L u c w) ∧
      ∀ k, Pieces (realize L) u c k ↔ ∃ w, Certificate L u c w ∧ w.length ≤ k := by
  intro u c hc he
  refine ⟨Search.selected_re u hc he none,fun k => Search.selected_re u hc he (some k),?_⟩
  intro m d hm hd L
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨Search.stable_iff_certificate hm hc,Search.pieces_iff_certificate hm hc⟩

/-- Corollary 2.3, the effective rational threshold reduction in free time. -/
theorem free_shift :
  ∃ f : Bits × Bits → Bits, Computable f ∧
    ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Table m d) (q : ℚ),
      f (ratCode q, encode L) = encode (shifted q L) ∧
      ∀ u, optimal (realize L) u .free < (q : ℝ) ↔ Stable (realize (shifted q L)) u .free := by
  refine ⟨shiftProgram,shiftProgram_pr.to_comp,?_⟩
  intro m d hm hd L q
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨shift_program L q,free_shift_iff hm L q⟩

end OpenLoop
end
