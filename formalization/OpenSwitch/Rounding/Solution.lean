module

public import OpenSwitch.Rounding.Statement
public import OpenSwitch.Proofs.Rounding
public import OpenSwitch.Proofs.Universal
public import OpenSwitch.Proofs.ResidualCoefficient

/-!
# Detecting integer witnesses by real durations

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 5.4 in the form independent of the choice of complete set. The only data
are a polynomial and its homogenizations. The conclusion includes rounding soundness. -/
theorem strict_rounding :
  ∀ (q ν : ℕ) (P : MvPolynomial (Fin (q+1)) ℤ)
    (F : ℕ → MvPolynomial (Fin (q+1)) ℤ), HomogeneousFamily ν P F →
    ∀ e,
      (∀ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) →
        residual ν (F e) x y < 1 → Rounded P e x) ∧
      (IntegerRoot P e ↔ ∃ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧
        residual ν (F e) x y < 1) ∧
      (IntegerRoot P e → ∃ x y : Vec (q+1), (∀ i, 0 < x i ∧ 0 < y i) ∧
        residual ν (F e) x y = 0) := by
  intro q ν P F hF e
  exact ⟨Rounding.sound hF e,Rounding.exact_test hF e,Rounding.positive_zero hF⟩

/-- The representation (5.5) and the commuting realization (5.7) for the source
of the many-piece reduction. Neither representation is an input hypothesis. -/
theorem integer_simulation :
  CompleteNat Halt ∧
    ∃ (q ν : ℕ) (P : MvPolynomial (Fin (q+1)) ℤ)
      (F : ℕ → MvPolynomial (Fin (q+1)) ℤ),
      HomogeneousFamily ν P F ∧ CoefficientFamily ν F ∧
      ∀ e, (Halt e ↔ IntegerRoot P e) ∧
        (Halt e ↔ ∃ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧
          residual ν (F e) x y < 1) ∧
        (Halt e → ∃ x y : Vec (q+1), (∀ i, 0 < x i ∧ 0 < y i) ∧
          residual ν (F e) x y = 0) := by
  obtain ⟨q,P,hP⟩ := Source.universal
  have h := Coefficient.family P
  refine ⟨halt_complete,q,_,P,_,h,Coefficient.coefficients P,fun e =>
    ⟨hP e,(hP e).trans (Rounding.exact_test h e),?_⟩⟩
  exact fun he => Rounding.positive_zero h ((hP e).mp he)

end OpenLoop
end
