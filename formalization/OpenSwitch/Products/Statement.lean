module

public import Statement

/-!
# Finite products and all observation times

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Proposition 2.2, background existence and finite real rates. The bound is independent
of the coefficient function and of the interval, even inside a hold. -/
def transition_bounds_goal : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c →
      (rates L u c).Nonempty ∧
      ∀ A, Admissible L u c A →
        (∃ F, Fundamental A F) ∧
        ∀ F, Fundamental A F → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
          ∀ K : ℝ, 0 ≤ K → (∀ i, ‖L i‖ ≤ K) →
            Real.exp (-K*(t-s)) ≤ ‖F s t‖ ∧ ‖F s t‖ ≤ Real.exp (K*(t-s))

/-- The fixed-time listed approximation in (2.2), for every free endpoint. -/
def same_time_approximation_goal : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) A F,
    Admissible L u .free A → Fundamental A F →
    ∀ K : ℝ, 0 ≤ K → (∀ i, ‖L i‖ ≤ K) → ∀ T : ℝ, 0 ≤ T → ∀ N : ℕ, 0 < N →
      ∃ w, Legal L .listed .free w ∧ elapsed w = T ∧
        ‖F 0 T - endpoint w‖ ≤ K^2 * T^2 * Real.exp (K*T) / N

/-- Proposition 2.2, the three greatest lower bounds and equality of the two free values. -/
def finite_products_goal : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c →
    let r := optimal L u c
    IsGLB (rates L u c) r ∧ IsGLB (wordRates L u c (fun X => ‖X‖)) r ∧
      IsGLB (wordRates L u c radius) r ∧
      (c = .free → optimal L .listed .free = optimal L .hull .free)

/-- Proposition 2.2 applied to a single legal period. The spectral test concerns the
given word itself. The decay bound on a successful repetition holds from every s. -/
def period_test_goal : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c → ∀ w, Legal L u c w → 0 < elapsed w →
      (GoodPeriod L u c w ↔ radius (endpoint w) < 1) ∧
      (∃ A, Admissible L u c A ∧ Repeats w A) ∧
      ∀ A, Admissible L u c A → Repeats w A →
        (Exponential A ↔ Uniform A) ∧
        ∀ F, Fundamental A F → growth F = Real.log (radius (endpoint w)) / elapsed w

/-- Existence equivalences. No assertion that every successful signal is periodic or
has a uniform bound from arbitrary starting times. -/
def stability_equivalences_goal : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c →
      (Stable L u c ↔ ∃ A, Admissible L u c A ∧ Attractive A) ∧
      (Stable L u c ↔ ∃ A, Admissible L u c A ∧ Uniform A) ∧
      (Stable L u c ↔ optimal L u c < 0) ∧
      (Stable L u c ↔ ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ radius (endpoint w) < 1) ∧
      (Stable L u c ↔ ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ ‖endpoint w‖ < 1) ∧
      (Stable L u c ↔ ∃ w, GoodPeriod L u c w)

/-- Corollary 2.3. Preserving the original number of holds in a certificate matters
even for k = 1. The power used by the norm test is internal to the verifier. -/
def positive_search_goal : Prop :=
  ∀ u c, ValidClock c → EffectiveClock c →
    REPred (language (switching u c)) ∧
    (∀ k, REPred (language (bounded u c k))) ∧
    ∀ (m d : ℕ), 0 < m → 0 < d → ∀ L : Table m d,
      (Stable (realize L) u c ↔ ∃ w, Certificate L u c w) ∧
      ∀ k, Pieces (realize L) u c k ↔ ∃ w, Certificate L u c w ∧ w.length ≤ k

/-- Corollary 2.3, the effective rational threshold reduction in free time. -/
def free_shift_goal : Prop :=
  ∃ f : Bits × Bits → Bits, Computable f ∧
    ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Table m d) (q : ℚ),
      f (ratCode q, encode L) = encode (shifted q L) ∧
      ∀ u, optimal (realize L) u .free < (q : ℝ) ↔ Stable (realize (shifted q L)) u .free

end OpenLoop
end
