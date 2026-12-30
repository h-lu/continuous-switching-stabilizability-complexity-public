module

public import OpenSwitch.Readouts.Statement
public import OpenSwitch.Proofs.SquareProof
public import OpenSwitch.Proofs.SignSource

/-!
# Square and sign readouts on the actual constructions

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 9.1 and the five-dimensional part of Proposition 9.4. One fixed polygon
handles every n ≥ 2. The height condition uses twice the list length. -/
theorem square_readout :
  ∃ (D R : ℚ) (m n h B : ℕ) (A : Table m 2) (f : ℕ → QVec 2) (C : Circuit n h),
    0 < m ∧ EqualityLetters D R A f B ∧
    HasLayout C ∧ Polygon A C 1 ∧ 4*B^(2*(2*m)) ≤ C.G^4 ∧
    ∀ j : ℕ, 2 ≤ j → (f j) 0 < 0 ∧ SquareTest A C (f j) := by
  exact PolyCircuit.square_source

/-- Lemma 9.2 and the other parts of Proposition 9.4. The entire circuits, not just
the decision bit or a real-valued existence witness, are computable from the input. -/
theorem sign_readout :
  CompleteNat Halt ∧
  ∃ (D R : ℚ) (m K : ℕ) (A : ℕ → Table m 2) (c δ : ℕ → ℚ)
    (n h : ℕ → ℕ) (C : ∀ e, Circuit (n e) (h e)),
    0 < m ∧ SeparationLetters D R A c ∧ EffectiveRat δ ∧
    Computable (fun e => circuitCode (C e)) ∧
    ∀ e, 0 < δ e ∧ δ e ≤ 1/2 ∧ h e ≤ K ∧ HasLayout (C e) ∧
      Polygon (release D (c e) (δ e) (A e)) (C e) 1 ∧
      SignTest (C e) (δ e) e ∧ SignLie (C e) (δ e) := by
  exact PolyCircuit.sign_source

end OpenLoop
end
