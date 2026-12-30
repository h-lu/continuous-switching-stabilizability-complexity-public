module

public import OpenSwitch.Digits.Statement
public import OpenSwitch.Proofs.DigitProgram

/-!
# The periodic digit graph and Appendix A

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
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
theorem digit_program :
  CompleteNat Halt ∧
    ∃ (k h l : ℕ) (M : Machine k) (I : Program h NumberOp)
      (G : Program l DigitOp) (ρ : ℕ → ℕ) (B : ℕ),
      Computable ρ ∧ Computable (fun e => targetNumber (ρ e)) ∧
      M.code M.accept = .stop ∧ CompleteNat (Accepts M) ∧
      NoExit I ∧ DigitBounds G B ∧ CompleteNat (Terminal G) ∧
      ∀ e, (Halt e ↔ Accepts M (ρ e)) ∧
        (Accepts M (ρ e) ↔ Reaches I numberMove 1 I.terminal (targetNumber (ρ e))) ∧
        (Reaches I numberMove 1 I.terminal (targetNumber (ρ e)) ↔ Terminal G (targetNumber (ρ e))) := by
  obtain ⟨k,M,ρ,hρ,ht,hs,hM,h⟩ := Counter.universal
  obtain ⟨j,I,hI,h₁⟩ := Number.number_program M
  obtain ⟨l,G,B,hG,h₂⟩ := Digit.digit_program I
  have hg (e : ℕ) : Reaches I numberMove 1 I.terminal (targetNumber (ρ e)) ↔
      Terminal G (targetNumber (ρ e)) := by
    rw [h₂,and_iff_right (Number.target_ge _)]
  have hT : CompleteNat (Terminal G) :=
    Counter.complete_of_reduction ((GraphCode.integer_re I).of_eq fun n => (h₂ n).symm)
      ht (fun e => (h e).trans ((h₁ _).trans (hg e)))
  exact ⟨halt_complete,k,j,l,M,I,G,ρ,B,hρ,ht,hs,hM,hI,hG,hT,
    fun e => ⟨h e,h₁ _,hg e⟩⟩

end OpenLoop
end
