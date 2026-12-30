module

public import Statement

/-!
# Detecting integer witnesses by real durations

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 5.4 in the form independent of the choice of complete set. The only data
are a polynomial and its homogenizations. The conclusion includes rounding soundness. -/
def strict_rounding_goal : Prop :=
  ∀ (q ν : ℕ) (P : MvPolynomial (Fin (q+1)) ℤ)
    (F : ℕ → MvPolynomial (Fin (q+1)) ℤ), HomogeneousFamily ν P F →
    ∀ e,
      (∀ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) →
        residual ν (F e) x y < 1 → Rounded P e x) ∧
      (IntegerRoot P e ↔ ∃ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧
        residual ν (F e) x y < 1) ∧
      (IntegerRoot P e → ∃ x y : Vec (q+1), (∀ i, 0 < x i ∧ 0 < y i) ∧
        residual ν (F e) x y = 0)

/-- The representation (5.5) and the commuting realization (5.7) for the source
of the many-piece reduction. Neither representation is an input hypothesis. -/
def integer_simulation_goal : Prop :=
  CompleteNat Halt ∧
    ∃ (q ν : ℕ) (P : MvPolynomial (Fin (q+1)) ℤ)
      (F : ℕ → MvPolynomial (Fin (q+1)) ℤ),
      HomogeneousFamily ν P F ∧ CoefficientFamily ν F ∧
      ∀ e, (Halt e ↔ IntegerRoot P e) ∧
        (Halt e ↔ ∃ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧
          residual ν (F e) x y < 1) ∧
        (Halt e → ∃ x y : Vec (q+1), (∀ i, 0 < x i ∧ 0 < y i) ∧
          residual ν (F e) x y = 0)

end OpenLoop
end
