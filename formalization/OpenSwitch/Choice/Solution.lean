module

public import OpenSwitch.Choice.Statement
public import OpenSwitch.Proofs.StaticComplete
public import OpenSwitch.Proofs.StaticFixed
public import OpenSwitch.Proofs.Spectral
public import OpenSwitch.Proofs.TwoHolds

/-!
# Theorem B and the static decision problem

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Proposition 4.1. The general and the restricted languages include their membership
reductions to the existential theory of the reals. -/
theorem static_complete :
  ERComplete (domain (fun _ _ _ => True)) (language constantProblem) ∧
    ERComplete (domain MetzlerMinusOne) (restricted MetzlerMinusOne constantProblem) := by
  exact ⟨StrictReal.general, StrictReal.structured⟩

/-- Proposition 4.2. The algorithm may depend on one fixed parameter. The other
parameter and all matrix entries are part of the bit input. -/
theorem static_fixed :
  (∀ r : ℕ, 0 < r → InP (restricted (fun m _ _ => m = r) constantProblem)) ∧
  (∀ r : ℕ, 0 < r → InP (restricted (fun _ d _ => d = r) constantProblem)) := by
  exact ⟨fun r _ => Decision.fixed_m r, fun r _ => Decision.fixed_d r⟩

/-- Theorem B, one convexified piece with free duration. -/
theorem theorem_B_one :
  (∀ (m d : ℕ), 0 < m → 0 < d → ∀ L : Table m d,
    Pieces (realize L) .hull .free 1 ↔ Static (realize L)) ∧
  ERComplete (domain (fun _ _ _ => True)) (language (bounded .hull .free 1)) ∧
  (∀ r : ℕ, 0 < r → InP (restricted (fun m _ _ => m = r) (bounded .hull .free 1))) ∧
  (∀ r : ℕ, 0 < r → InP (restricted (fun _ d _ => d = r) (bounded .hull .free 1))) := by
  have he (m d : ℕ) (hd : 0 < d) (L : Table m d) :
      bounded .hull .free 1 m d L ↔ constantProblem m d L := by
    let _ : NeZero d := ⟨hd.ne'⟩
    exact pieces_one trivial
  have hr (D : Problem) :
      restricted D (bounded .hull .free 1) = restricted D constantProblem := by
    funext w
    apply propext
    constructor
    · rintro ⟨m,d,L,hm,hd,hw,hD,h⟩
      exact ⟨m,d,L,hm,hd,hw,hD,(he m d hd L).mp h⟩
    · rintro ⟨m,d,L,hm,hd,hw,hD,h⟩
      exact ⟨m,d,L,hm,hd,hw,hD,(he m d hd L).mpr h⟩
  have hg : language (bounded .hull .free 1) = language constantProblem := by
    simpa only [restricted,true_and] using hr (fun _ _ _ => True)
  exact ⟨fun m d _ => he m d, hg.symm ▸ static_complete.1,
    fun r h => by rw [hr]; exact static_fixed.1 r h,
    fun r h => by rw [hr]; exact static_fixed.2 r h⟩

/-- Theorem B and the minimum-dwell extension following its proof. The two-piece
witnesses, the free listed equivalence, and the effective fixed-size construction
are required of one and the same map, independent of k and the physical dwell. -/
theorem theorem_B_many :
  CompleteNat Halt ∧
    ∃ (m d : ℕ) (D : Table m d) (C : ℕ → RatMat d), 0 < m ∧ 0 < d ∧
      TwoReduction D C ∧
      ∀ k : ℕ, 2 ≤ k → ∀ c, ValidClock c → ContinuousClock c → EffectiveClock c →
        FixedComplete (m+1) d (bounded .hull c k) ∧
        SigmaComplete (domain (fun _ _ _ => True)) (language (bounded .hull c k)) := by
  exact paper_B_many

end OpenLoop
end
