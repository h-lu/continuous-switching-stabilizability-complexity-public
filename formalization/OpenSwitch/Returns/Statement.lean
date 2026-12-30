module

public import Statement

/-!
# Rank-one returns and positive coordinates

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 5.1, first part. Every positive real duration is quantified before passing
to arbitrary measurable endpoints in the enlarged hull. Includes the constrained
listed version in the proof. -/
def obstruction_by_return_goal : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (D : Family m d) (u f : Vec d) (b : ℝ),
    0 < b → gain f 1 u = 1 →
      let L := appendMode D (back b u f)
      ((∀ w, Legal D .listed .free w → 1 ≤ gain f (endpoint w) u) →
        (∀ X, FiniteEndpoint L .hull .free X → 1 ≤ gain f X u) ∧ ¬ Stable L .hull .free) ∧
      ∀ c, ValidClock c →
        (∀ w, Legal D .listed c w → 1 ≤ gain f (endpoint w) u) →
          ∀ w, Legal L .listed c w → 1 ≤ gain f (endpoint w) u

/-- Lemma 5.1, fixed holds, free rescaling and the zero-gain endpoint. The last
clause admits the return already inside X and covers all clocks of Definition 2.1. -/
def success_by_return_goal : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (D : Family m d) (u f : Vec d) (b : ℝ),
    0 < b → gain f 1 u = 1 →
      let C := back b u f
      let L := appendMode D C
      (∀ c, ValidClock c → ∀ w, Legal D .listed c w → |gain f (endpoint w) u| < 1 →
        ∃ T : ℝ, ∀ t : ℝ, T ≤ t → Duration c t → GoodPeriod L .listed c (w ++ [(t,C)])) ∧
      (∀ w, Legal D .listed .free w → gain f (endpoint w) u < 1 →
        ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ |gain f (endpoint (dilate θ w)) u| < 1 ∧
          ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
            GoodPeriod L .listed .free (dilate θ w ++ [(t,C)])) ∧
      (∀ a c, ValidClock c → ∀ X, FiniteEndpoint L a c X → gain f X u = 0 →
        optimal L a c ≤ -b/2) ∧
      (Commuting D → Stable L .hull .free → TwoHolds D C .free)

/-- Construction 5.2. The choices work for all rational rows in a fixed bounded box.
The uniform assertion covers the normalized rows used in the proof of B. -/
def positive_lift_goal : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Table m d) (v : QVec d) (B : ℚ),
    0 < B → ∃ (a₀ : ℕ) (η₀ : ℚ), 0 < a₀ ∧ 0 < η₀ ∧
      ∀ (a : ℕ) (η : ℚ), a₀ ≤ a → 0 < η → η ≤ η₀ →
        ∀ f : QVec d, pairQ f v = 0 → (∀ j, |f j| ≤ B) → PositiveLift L a η v f

/-- Example 5.3. The exact auxiliary gain, all listed grid evaluations, the
physical pair, the open segment and both switching conclusions. -/
def sine_example_goal : Prop :=
  let S := basisChange 2
  let f := asReal sineF
  let u := asReal sineU
  S.det ≠ 0 ∧
    sinePair 0 = realMat (S * sineD * S⁻¹) ∧ sinePair 1 = realMat (S * sineC * S⁻¹) ∧
    (∀ t : ℝ, 0 ≤ t →
      gain f (flow (realMat sineD) t) u = 1 + Real.exp (-4*t) * Real.sin t / 16) ∧
    (∀ q : ℕ, gain f (flow (realMat sineD) ((q : ℝ)*Real.pi)) u = 1) ∧
    (∀ w, Legal sineAux .listed (.grid Real.pi 1) w → gain f (endpoint w) u = 1) ∧
    CriticalMetzler sinePair ∧ ¬ Static sinePair ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ eig ((1-p) • sinePair 0 + p • sinePair 1)) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      GoodPeriod sinePair .listed .free [(3*Real.pi/2,sinePair 0),(t,sinePair 1)]) ∧
    ¬ Stable sinePair .listed (.grid Real.pi 1)

end OpenLoop
end
