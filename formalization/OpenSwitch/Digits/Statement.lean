module

public import Statement

/-!
# The periodic digit graph and Appendix A

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 7.2 and the input reduction in Appendix A. The two-counter machine,
the reversed integer graph and the legal prefix graph are all existential outputs.
No accepting computation is supplied as an assumption. -/
def digit_program_goal : Prop :=
  CompleteNat Halt ∧
    ∃ (k h l : ℕ) (M : Machine k) (I : Program h NumberOp)
      (G : Program l DigitOp) (ρ : ℕ → ℕ) (B : ℕ),
      Computable ρ ∧ Computable (fun e => targetNumber (ρ e)) ∧
      M.code M.accept = .stop ∧ CompleteNat (Accepts M) ∧
      NoExit I ∧ DigitBounds G B ∧ CompleteNat (Terminal G) ∧
      ∀ e, (Halt e ↔ Accepts M (ρ e)) ∧
        (Accepts M (ρ e) ↔ Reaches I numberMove 1 I.terminal (targetNumber (ρ e))) ∧
        (Reaches I numberMove 1 I.terminal (targetNumber (ρ e)) ↔ Terminal G (targetNumber (ρ e)))

end OpenLoop
end
