module

public import OpenSwitch.Polygon.Statement
public import OpenSwitch.Proofs.PolygonPrograms

/-!
# Planar letters, rational projections and long paths

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 8.1. A uniform bound on the number of boosts, with exactly one optional edge. -/
theorem optional_boosts :
  ∃ K : ℕ, ∀ (M : RatMat 2) (D : ℚ), 0 < D → D < 1 →
    PlanarSpectrum M D → OptionalEdge M K := by
  exact ⟨22,fun _ _ => PolyCircuit.optional⟩

/-- Construction 8.2 and Lemmas 8.3–8.4. Every preset admits the prescribed
realization for each positive rational displacement and a choice for each real
jump bound. A sufficiently large gain also gives both arbitrary-path estimates. -/
theorem polygon_paths :
  ∀ (m : ℕ), 0 < m → ∀ (D : ℚ) (A : Table m 2), 0 < D → D < 1 →
    (∀ i, PlanarSpectrum (A i) D) →
    (∀ (n h : ℕ) (P : Preset m n h), FixedData A P →
      (∀ ε : ℚ, 0 < ε → ∃ C, Implemented A P ε C) ∧
      ∀ L : ℝ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
        0 < ε ∧ Implemented A P ε C ∧ JumpBounds C L) ∧
    ∀ K : ℕ, ∃ (n h : ℕ) (P : Preset m n h),
      K ≤ P.G ∧ FixedData A P ∧ Doubles A P.G ∧
      ∀ L : ℝ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
        0 < ε ∧ Implemented A P ε C ∧ K ≤ C.G ∧ HasLayout C ∧ Polygon A C L := by
  intro m _ D A hd he hs
  open PolyCircuit in
    constructor
    · intro n h P ha
      refine ⟨fun ε hε => ⟨_,implemented ha hε⟩,?_⟩
      intro L hl
      obtain ⟨r,hr⟩ := exists_rat_gt L
      have hp := fitted_pos P r
      exact ⟨_,_,hp,implemented ha hp,fitted_bounds ha hl hr.le⟩
    intro K
    choose b hb _ using fun i => block_exists hd he (hs i)
    obtain ⟨hk,hg,hh⟩ := enough _ hb K
    let G := gainSize K b
    let E := (G:ℚ)^2+1
    have ha := setup_fixed (E := E) hg (by unfold E; linarith) hb
    refine ⟨_,_,setup b G E,hk,ha,hh,?_⟩
    intro L hl
    obtain ⟨r,hr⟩ := exists_rat_gt L
    have hp := fitted_pos (setup b G E) r
    exact ⟨_,_,hp,implemented ha hp,hk,has_layout ha (setup_centered _ _ _) hp,polygon ha hh hl hr.le⟩

/-- Uniform rational construction. The preset is chosen before L. The same
total algorithm returns ε and the circuit for any valid preset, including the
one used by the original constructor on the list, D, jump bound and threshold. -/
theorem polygon_effective :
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
          f (encode A ++ ratCode D ++ ratCode L ++ natCode K) = circuitCode C := by
  open PolyCircuit in
    obtain ⟨f,fit,hf,hfit,hspec,hmain⟩ := programs
    refine ⟨f,chooseProgram,fit,hf,choose_comp,hfit,?_⟩
    intro m _ D A hd he hs
    constructor
    · intro n h P ha L hl
      have hp := fitted_pos P L
      exact ⟨_,_,hp,implemented ha hp,fitted_bounds ha (Rat.cast_pos.mpr hl) le_rfl,hspec A D P L⟩
    intro K
    obtain ⟨hk,ha,ht⟩ := chosen_spec A hd he hs K
    refine ⟨_,_,makePreset A K,hk,ha,ht,choose_ok A D K,?_⟩
    intro L hl
    obtain ⟨hk',hc,hp⟩ := make_good A hd he hs K hl
    have hpos := fitted_pos (makePreset A K) L
    exact ⟨_,_,hpos,implemented ha hpos,hk',hc,hp,hspec _ _ _ _,hmain _ _ _ _⟩

end OpenLoop
end
