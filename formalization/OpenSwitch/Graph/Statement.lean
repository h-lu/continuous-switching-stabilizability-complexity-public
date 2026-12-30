module

public import Statement

/-!
# Theorem A and the symmetric comparison

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Proposition 3.1. Pointwise comparison for every measurable simplex signal and
every minimizer when h ≥ 0. The strict test has no sign condition on h. -/
def symmetric_comparison_goal : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (M : Mat n), Symmetric M →
    ∀ a b : ℝ, b ≤ a → 0 < b →
      let L := arrows M a b
      let h := minimumQ M
      (∃ p, Minimizer M p) ∧
      (Static L ↔ h < a*b) ∧
      (∀ u, Stable L u .free ↔ h < a*b) ∧
      (0 ≤ h → ∀ p, Minimizer M p →
        let B := arrow M a b p
        (∀ q : ℝ → Vec n, AEMeasurable q (volume.restrict (Ici 0)) →
          (∀ t : ℝ, 0 ≤ t → Simplex (q t)) → Compares (fun t => arrow M a b (q t)) B) ∧
        abscissa B = root a b h ∧ AttainedBy L B (root a b h) ∧
        ∀ u, optimal L u .free = root a b h)

/-- Theorem A, the exact exponent, attainment by every maximum independent set and
the decision threshold. The boundary case is included in the comparison. -/
def theorem_A_rate_goal : Prop :=
  ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n →
    let L := realize (graphTable G j)
    let b : ℝ := graphB j
    let M := realMat (graphM G)
    minimumQ M = 1 / (alpha G : ℝ) ∧
    (Static L ↔ j ≤ alpha G) ∧
    (∀ u, optimal L u .free = graphRate G j ∧ (Stable L u .free ↔ j ≤ alpha G)) ∧
    ∀ S, Independent G S → S.card = alpha G →
      let p := massOn S
      let B := arrow M 1 b p
      Minimizer M p ∧ AttainedBy L B (graphRate G j) ∧
        (∀ u A, Admissible L u .free A → Compares A B) ∧
        (alpha G = j-1 → graphRate G j = 0 ∧ ∀ t : ℝ, 0 ≤ t →
          flow B t (Fin.last n) (Fin.last n) = (1 + b * Real.exp (-(1+b)*t))/(1+b))

/-- Theorem A on binary graph tables. Both encodings, NP membership and hardness
are conclusions. -/
def theorem_A_complexity_goal : Prop :=
  GraphConversion ∧
    ∀ u, NPComplete (onGraphs (fun _ _ _ => True)) (onGraphs (switching u .free))

/-- Corollary 3.2. Symmetric arrows allow arbitrary rational signs. -/
def symmetric_complexity_goal : Prop :=
  NPComplete (onArrows (fun _ _ _ => True)) (onArrows constantProblem) ∧
    ∀ u, NPComplete (onArrows (fun _ _ _ => True)) (onArrows (switching u .free))

/-- Corollary 3.3. Shortest by piece count, with the stated duration in every order. -/
def shortest_listed_goal : Prop :=
  ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n → j ≤ alpha G →
    let L := realize (graphTable G j)
    IsLeast {k | Pieces L .listed .free k} j ∧
      ∀ w : List (Fin n), w.Nodup → w.length = j → Independent G w.toFinset →
        GoodPeriod L .listed .free (graphPeriod G j w)

/-- Proposition 3.4. The lower and upper constants may depend on the instance.
One locally finite listed signal attains the free bound on all time intervals. -/
def listed_dwell_cost_goal : Prop :=
  ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n → 2 ≤ alpha G →
    let L := realize (graphTable G j)
    let r := optimal L .listed .free
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      c*Δ^2 ≤ optimal L .listed (.dwell Δ) - r ∧
      optimal L .listed (.dwell Δ) - r ≤ C*Δ^2) ∧
    ∃ A F, ∃ K : ℝ, Admissible L .listed .free A ∧ Concatenated L .listed .free A ∧
      Fundamental A F ∧ 0 < K ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖F s t‖ ≤ K * Real.exp (r*(t-s))

end OpenLoop
end
