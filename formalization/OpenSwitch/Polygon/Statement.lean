module

public import Statement

/-!
# Planar letters, rational projections and long paths

Open obligations from Haibo Lu, 24 December 2026. Each definition is the
type requested of a future proof. This module makes no theorem assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 8.1. A uniform bound on the number of boosts, with exactly one optional edge. -/
def optional_boosts_goal : Prop :=
  ∃ K : ℕ, ∀ (M : RatMat 2) (D : ℚ), 0 < D → D < 1 →
    PlanarSpectrum M D → OptionalEdge M K

/-- Construction 8.2 and Lemmas 8.3–8.4. Every preset admits the prescribed
realization for each positive rational displacement and a choice for each real
jump bound. A sufficiently large gain also gives both arbitrary-path estimates. -/
def polygon_paths_goal : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (D : ℚ) (A : Table m 2), 0 < D → D < 1 →
    (∀ i, PlanarSpectrum (A i) D) →
    (∀ (n h : ℕ) (P : Preset m n h), FixedData A P →
      (∀ ε : ℚ, 0 < ε → ∃ C, Implemented A P ε C) ∧
      ∀ L : ℝ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
        0 < ε ∧ Implemented A P ε C ∧ JumpBounds C L) ∧
    ∀ K : ℕ, ∃ (n h : ℕ) (P : Preset m n h),
      K ≤ P.G ∧ FixedData A P ∧ Doubles A P.G ∧
      ∀ L : ℝ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
        0 < ε ∧ Implemented A P ε C ∧ K ≤ C.G ∧ HasLayout C ∧ Polygon A C L

/-- Uniform rational construction. The preset is chosen before L. The same
total algorithm returns ε and the circuit for any valid preset, including the
one used by the original constructor on the list, D, jump bound and threshold. -/
def polygon_effective_goal : Prop :=
  ∃ f choose fit : Bits → Bits, Computable f ∧ Computable choose ∧ Computable fit ∧
    ∀ (m : ℕ), 0 < m → ∀ (D : ℚ) (A : Table m 2), 0 < D → D < 1 →
      (∀ i, PlanarSpectrum (A i) D) →
      (∀ (n h : ℕ) (P : Preset m n h), FixedData A P →
        ∀ L : ℚ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
          0 < ε ∧ Implemented A P ε C ∧ JumpBounds C L ∧
          fit (encode A ++ ratCode D ++ presetCode P ++ ratCode L) =
            ratCode ε ++ circuitCode C) ∧
      ∀ K : ℕ, ∃ (n h : ℕ) (P : Preset m n h),
        K ≤ P.G ∧ FixedData A P ∧ Doubles A P.G ∧
        choose (encode A ++ ratCode D ++ natCode K) = presetCode P ∧
        ∀ L : ℚ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
          0 < ε ∧ Implemented A P ε C ∧ K ≤ C.G ∧ HasLayout C ∧ Polygon A C L ∧
          fit (encode A ++ ratCode D ++ presetCode P ++ ratCode L) =
            ratCode ε ++ circuitCode C ∧
          f (encode A ++ ratCode D ++ ratCode L ++ natCode K) = circuitCode C

end OpenLoop
end
