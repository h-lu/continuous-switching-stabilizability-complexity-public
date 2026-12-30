module

public import Statement

/-!
# Two unconstrained planar product problems

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 7.1. Both reductions have a common rational spectral pair and a common
exterior. The second list has fixed length independent of input and δ. -/
def planar_letters_goal : Prop :=
  CompleteNat Halt ∧
    ∃ (D R : ℚ) (m k B : ℕ) (A : Table m 2) (f : ℕ → QVec 2)
      (M : ℕ → Table k 2) (c : ℕ → ℚ),
      0 < m ∧ 0 < k ∧ EqualityLetters D R A f B ∧ SeparationLetters D R M c

end OpenLoop
end
