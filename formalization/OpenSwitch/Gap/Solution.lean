module

public import OpenSwitch.Gap.Statement
public import OpenSwitch.Proofs.GapReduction

/-!
# Theorem 9.3 and the finite zero

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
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
theorem theorem_9_3 :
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
                    (gapSide (m+1) u c (fun r => r = 1)) := by
  obtain ⟨F⟩ := PolyCircuit.has_family
  exact ⟨halt_complete,F.K,F.P,F.a,F.f,F.pos,F.table,
    Calc.vector_out.to_comp.comp F.a_comp,Calc.vector_out.to_comp.comp F.f_comp,
    fun e => ⟨(F.test e).2.1,F.proj e,F.gap_correct e⟩,F.gap_reduction,
    PolyCircuit.gap_undecidable F.gap_reduction⟩

end OpenLoop
end
