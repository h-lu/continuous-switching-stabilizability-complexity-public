module

public import OpenSwitch.Low.Statement
public import OpenSwitch.Proofs.ConeDecision
public import OpenSwitch.Proofs.SixHard

/-!
# Theorem C, full Lie algebras and the cone test

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Theorem C and Proposition 9.4 in dimension five. All ordinary projections and
the explicit common cone are fixed before the input. The map varies only the last
projection and is the same for all timing rules. -/
theorem theorem_C_five :
  CompleteNat Halt ∧
    ∃ (m n : ℕ) (P : Table m 5) (R : ℕ → RatMat 5) (U : Fin n → Embed),
      0 < m ∧ 0 < n ∧ (∀ i, Projection 3 (P i)) ∧ VaryingReturn R ∧
      CommonPolygon (fun e => fiveTable P (R e)) U ∧
      LowReduction (fun e => fiveTable P (R e)) ∧ AllClocksComplete (m+1) 5 := by
  exact PolyCircuit.five_source

/-- Theorem C and Proposition 9.4 in dimension six. The same list length works
for the unrestricted shape and the full strictly Metzler input language. -/
theorem theorem_C_six :
  CompleteNat Halt ∧
    ∃ (m : ℕ) (T : ℕ → Table m 6), 0 < m ∧
      SixStructure T ∧ LowReduction T ∧ AllClocksComplete m 6 ∧
      ∀ c, ValidClock c → EffectiveClock c → ∀ u,
        SigmaComplete (domain (SixMetzler m)) (restricted (SixMetzler m) (switching u c)) := by
  exact PolyCircuit.six_source

/-- Proposition 9.5 for every real list in every positive dimension. The witness
is chosen before the whole unbounded family of finite words. -/
theorem cone_obstruction :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) K, ProperCone K → Preserves L K →
    ∀ u, (0 ≤ optimal L u .free ↔ ConeWitness L) ∧
         (0 ≤ optimal L u .free ↔ SymmetricExtension L u) := by
  exact fun _ _ hm hd _ _ hk hp => ConeProof.obstruction hm hd hk hp

/-- The undecidable unit-vector test after Proposition 9.5. The same fixed-size
promise remains undecidable on explicit polygon cones, supplied or omitted. -/
theorem cone_undecidable :
  ∃ m : ℕ, 0 < m ∧
    ¬ PromiseTest (properSide m id) (properSide m Not) ∧
    ∀ supplied : Bool, ¬ PromiseTest (coneSide m supplied id) (coneSide m supplied Not) := by
  obtain ⟨_,m,_,_,_,_,_,_,_,_,hc,hl,_⟩ := PolyCircuit.five_source
  exact ⟨m+1,Nat.succ_pos _,ConeProof.undecidable (Nat.succ_pos _) hc hl⟩

end OpenLoop
end
