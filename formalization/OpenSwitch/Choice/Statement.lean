module

public import Statement

/-!
# Theorem B and the static decision problem

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Proposition 4.1. The general and the restricted languages include their membership
reductions to the existential theory of the reals. -/
def static_complete_goal : Prop :=
  ERComplete (domain (fun _ _ _ => True)) (language constantProblem) ∧
    ERComplete (domain MetzlerMinusOne) (restricted MetzlerMinusOne constantProblem)

/-- Proposition 4.2. The algorithm may depend on one fixed parameter. The other
parameter and all matrix entries are part of the bit input. -/
def static_fixed_goal : Prop :=
  (∀ r : ℕ, 0 < r → InP (restricted (fun m _ _ => m = r) constantProblem)) ∧
  (∀ r : ℕ, 0 < r → InP (restricted (fun _ d _ => d = r) constantProblem))

/-- Theorem B, one convexified piece with free duration. -/
def theorem_B_one_goal : Prop :=
  (∀ (m d : ℕ), 0 < m → 0 < d → ∀ L : Table m d,
    Pieces (realize L) .hull .free 1 ↔ Static (realize L)) ∧
  ERComplete (domain (fun _ _ _ => True)) (language (bounded .hull .free 1)) ∧
  (∀ r : ℕ, 0 < r → InP (restricted (fun m _ _ => m = r) (bounded .hull .free 1))) ∧
  (∀ r : ℕ, 0 < r → InP (restricted (fun _ d _ => d = r) (bounded .hull .free 1)))

/-- Theorem B and the minimum-dwell extension following its proof. The two-piece
witnesses, the free listed equivalence, and the effective fixed-size construction
are required of one and the same map, independent of k and the physical dwell. -/
def theorem_B_many_goal : Prop :=
  CompleteNat Halt ∧
    ∃ (m d : ℕ) (D : Table m d) (C : ℕ → RatMat d), 0 < m ∧ 0 < d ∧
      TwoReduction D C ∧
      ∀ k : ℕ, 2 ≤ k → ∀ c, ValidClock c → ContinuousClock c → EffectiveClock c →
        FixedComplete (m+1) d (bounded .hull c k) ∧
        SigmaComplete (domain (fun _ _ _ => True)) (language (bounded .hull c k))

end OpenLoop
end
