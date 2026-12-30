module

public import OpenSwitch.Letters.Statement
public import OpenSwitch.Proofs.LetterComputation

/-!
# Two unconstrained planar product problems

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 7.1. Both reductions have a common rational spectral pair and a common
exterior. The second list has fixed length independent of input and δ. -/
theorem planar_letters :
  CompleteNat Halt ∧
    ∃ (D R : ℚ) (m k B : ℕ) (A : Table m 2) (f : ℕ → QVec 2)
      (M : ℕ → Table k 2) (c : ℕ → ℚ),
      0 < m ∧ 0 < k ∧ EqualityLetters D R A f B ∧ SeparationLetters D R M c := by
  obtain ⟨h,B,G,S,φ,hG,hφ,h₂,h⟩ := Letters.letter_source
  obtain ⟨H,hH⟩ := S.equality hG
  exact ⟨halt_complete,S.D,S.R,_,_,H,S.table 0,S.row,fun e => S.table (φ e),
    fun e => S.c (φ e),Letters.Equipment.size_pos G,Letters.Equipment.size_pos G,
    hH,S.separation hφ h₂ h⟩

end OpenLoop
end
