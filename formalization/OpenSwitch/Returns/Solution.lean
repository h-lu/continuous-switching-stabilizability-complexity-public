module

public import OpenSwitch.Returns.Statement
public import OpenSwitch.Proofs.SineEig

/-!
# Rank-one returns and positive coordinates

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Lemma 5.1, first part. Every positive real duration is quantified before passing
to arbitrary measurable endpoints in the enlarged hull. Includes the constrained
listed version in the proof. -/
theorem obstruction_by_return :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (D : Family m d) (u f : Vec d) (b : ℝ),
    0 < b → gain f 1 u = 1 →
      let L := appendMode D (back b u f)
      ((∀ w, Legal D .listed .free w → 1 ≤ gain f (endpoint w) u) →
        (∀ X, FiniteEndpoint L .hull .free X → 1 ≤ gain f X u) ∧ ¬ Stable L .hull .free) ∧
      ∀ c, ValidClock c →
        (∀ w, Legal D .listed c w → 1 ≤ gain f (endpoint w) u) →
          ∀ w, Legal L .listed c w → 1 ≤ gain f (endpoint w) u := by
  intro m d _ hd D u f b hb h
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨fun hp => ⟨fun X hx => return_all h hb hp hx,return_obstructs h hb hp⟩,
    fun c _ hp w hw => return_bound h hb hp hw⟩

/-- Lemma 5.1, fixed holds, free rescaling and the zero-gain endpoint. The last
clause admits the return already inside X and covers all clocks of Definition 2.1. -/
theorem success_by_return :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (D : Family m d) (u f : Vec d) (b : ℝ),
    0 < b → gain f 1 u = 1 →
      let C := back b u f
      let L := appendMode D C
      (∀ c, ValidClock c → ∀ w, Legal D .listed c w → |gain f (endpoint w) u| < 1 →
        ∃ T : ℝ, ∀ t : ℝ, T ≤ t → Duration c t → GoodPeriod L .listed c (w ++ [(t,C)])) ∧
      (∀ w, Legal D .listed .free w → gain f (endpoint w) u < 1 →
        ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ |gain f (endpoint (dilate θ w)) u| < 1 ∧
          ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
            GoodPeriod L .listed .free (dilate θ w ++ [(t,C)])) ∧
      (∀ a c, ValidClock c → ∀ X, FiniteEndpoint L a c X → gain f X u = 0 →
        optimal L a c ≤ -b/2) ∧
      (Commuting D → Stable L .hull .free → TwoHolds D C .free) := by
  intro m d hm hd D u f b hb h
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun c _ w hw hg => long_return h hb (hw.append_mode _) (Allowed.last _ _ _) hg,
    ?_,fun a c hc X hx hg => zero_gain_rate (Nat.succ_pos _) hc h hb (Allowed.last _ _ _) hx hg,
    two_commuting hm h hb⟩
  intro w hw hg
  obtain ⟨θ,hθ,hle,hg'⟩ := shrink_gain h hg
  exact ⟨θ,hθ,hle,hg',
    long_free h hb ((hw.dilate_free hθ).append_mode _) (Allowed.last _ _ _) hg'⟩

/-- Construction 5.2. The choices work for all rational rows in a fixed bounded box.
The uniform assertion covers the normalized rows used in the proof of B. -/
theorem positive_lift :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Table m d) (v : QVec d) (B : ℚ),
    0 < B → ∃ (a₀ : ℕ) (η₀ : ℚ), 0 < a₀ ∧ 0 < η₀ ∧
      ∀ (a : ℕ) (η : ℚ), a₀ ≤ a → 0 < η → η ≤ η₀ →
        ∀ f : QVec d, pairQ f v = 0 → (∀ j, |f j| ≤ B) → PositiveLift L a η v f := by
  intro m d _ _ L v B hB
  obtain ⟨a₀,η₀,ha,hη,H⟩ := Lift.uniform_lift L v hB
  exact ⟨a₀,η₀,ha,hη,fun a η ha' hη' hη'' f _ hf => H a η ha' hη' hη'' f hf⟩

/-- Example 5.3. The exact auxiliary gain, all listed grid evaluations, the
physical pair, the open segment and both switching conclusions. -/
theorem sine_example :
  let S := basisChange 2
  let f := asReal sineF
  let u := asReal sineU
  S.det ≠ 0 ∧
    sinePair 0 = realMat (S * sineD * S⁻¹) ∧ sinePair 1 = realMat (S * sineC * S⁻¹) ∧
    (∀ t : ℝ, 0 ≤ t →
      gain f (flow (realMat sineD) t) u = 1 + Real.exp (-4*t) * Real.sin t / 16) ∧
    (∀ q : ℕ, gain f (flow (realMat sineD) ((q : ℝ)*Real.pi)) u = 1) ∧
    (∀ w, Legal sineAux .listed (.grid Real.pi 1) w → gain f (endpoint w) u = 1) ∧
    CriticalMetzler sinePair ∧ ¬ Static sinePair ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ eig ((1-p) • sinePair 0 + p • sinePair 1)) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      GoodPeriod sinePair .listed .free [(3*Real.pi/2,sinePair 0),(t,sinePair 1)]) ∧
    ¬ Stable sinePair .listed (.grid Real.pi 1) := by
  exact ⟨Lift.det_ne 2,Sine.physical.1,Sine.physical.2,Sine.response,Sine.sample,Sine.grid,
    Sine.critical,Sine.no_static,Sine.positive_root,Sine.free,Sine.sampled⟩

end OpenLoop
end
