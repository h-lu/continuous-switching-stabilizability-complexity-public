module

public import Statement

/-!
# Theorem 9.3 and the finite zero

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Theorem 9.3 with Proposition 9.4. The proof must produce the finite zero before
the scalar shift, as well as the two-sided promised map and the undecidability result.
The clock and control quantifiers occur inside the fixed choice of reduction. -/
def theorem_9_3_goal : Prop :=
  CompleteNat Halt ∧
  ∃ (m : ℕ) (P : ℕ → Table m 5) (a g : ℕ → QVec 5),
    0 < m ∧ EffectiveTable P ∧ EffectiveVector a ∧ EffectiveVector g ∧
    (∀ e, pairQ (g e) (a e) = 1 ∧ (∀ i, Projection 3 (P e i)) ∧
      ∀ u c, GapClass u c →
        let L := realize (beforeGap (P e) (a e) (g e))
        (Halt e → FiniteZero (P e) (a e) (g e) u c ∧ optimal L u c ≤ -2) ∧
        (¬ Halt e → optimal L u c = 0)) ∧
    GapReduction (fun e => shifted (-1) (beforeGap (P e) (a e) (g e))) ∧
    ∀ u c, GapClass u c →
      ¬ PromiseTest (gapSide (m+1) u c (fun r => r ≤ -1))
                    (gapSide (m+1) u c (fun r => r = 1))

end OpenLoop
end
