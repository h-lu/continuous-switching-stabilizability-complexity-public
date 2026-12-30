module

public import Statement

/-!
# One and two dimensions

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- The scalar observation preceding Proposition 6.1. -/
def scalar_formula_goal : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (L : Family m 1) u,
    IsLeast (Set.range (fun i => L i 0 0)) (optimal L u .free)

/-- Proposition 6.1, both branches of the exact real formula. CanTurn requires one
common orientation and allows a different witness mode at each nonzero vector. -/
def planar_formula_goal : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (L : Family m 2) u,
    IsLeast (planarCandidates L) (optimal L u .free)

/-- Proposition 6.1, the strict bit-model decision for arbitrary rational planar lists.
One machine must handle all lengths and all entry sizes. -/
def planar_polynomial_goal : Prop :=
  ∀ u, InP (restricted (fun _ d _ => d = 2) (switching u .free))

end OpenLoop
end
