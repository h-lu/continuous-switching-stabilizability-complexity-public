module

public import OpenSwitch.Graph.Statement
public import OpenSwitch.Proofs.UniformCycles
public import OpenSwitch.Proofs.ArrowComplete

/-!
# Theorem A and the symmetric comparison

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- Proposition 3.1. Pointwise comparison for every measurable simplex signal and
every minimizer when h ≥ 0. The strict test has no sign condition on h. -/
theorem symmetric_comparison :
  ∀ (n : ℕ), 0 < n → ∀ (M : Mat n), Symmetric M →
    ∀ a b : ℝ, b ≤ a → 0 < b →
      let L := arrows M a b
      let h := minimumQ M
      (∃ p, Minimizer M p) ∧
      (Static L ↔ h < a*b) ∧
      (∀ u, Stable L u .free ↔ h < a*b) ∧
      (0 ≤ h → ∀ p, Minimizer M p →
        let B := arrow M a b p
        (∀ q : ℝ → Vec n, AEMeasurable q (volume.restrict (Ici 0)) →
          (∀ t : ℝ, 0 ≤ t → Simplex (q t)) → Compares (fun t => arrow M a b (q t)) B) ∧
        abscissa B = root a b h ∧ AttainedBy L B (root a b h) ∧
        ∀ u, optimal L u .free = root a b h) := by
  intro n hn M hM a b hab hb
  obtain ⟨hs,ht⟩ := arrow_test hn hM hab hb
  refine ⟨minimizer_exists hn M,hs,ht,fun hh p hp => ?_⟩
  exact ⟨fun q hq h => (arrow_signal M a b hq h).compares hn hM hab hp hh,
    arrow_optimal hn hM hab hp hh⟩

/-- Theorem A, the exact exponent, attainment by every maximum independent set and
the decision threshold. The boundary case is included in the comparison. -/
theorem theorem_A_rate :
  ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n →
    let L := realize (graphTable G j)
    let b : ℝ := graphB j
    let M := realMat (graphM G)
    minimumQ M = 1 / (alpha G : ℝ) ∧
    (Static L ↔ j ≤ alpha G) ∧
    (∀ u, optimal L u .free = graphRate G j ∧ (Stable L u .free ↔ j ≤ alpha G)) ∧
    ∀ S, Independent G S → S.card = alpha G →
      let p := massOn S
      let B := arrow M 1 b p
      Minimizer M p ∧ AttainedBy L B (graphRate G j) ∧
        (∀ u A, Admissible L u .free A → Compares A B) ∧
        (alpha G = j-1 → graphRate G j = 0 ∧ ∀ t : ℝ, 0 ≤ t →
          flow B t (Fin.last n) (Fin.last n) = (1 + b * Real.exp (-(1+b)*t))/(1+b)) := by
  intro n j G hG hj hjn
  have hn : 0 < n := by omega
  obtain ⟨hs,ht⟩ := hG.test hn hj
  refine ⟨hG.minimum hn,hs,fun u => ⟨hG.rate hn hj u,ht u⟩,fun S h he => ?_⟩
  have hp := h.minimizer he hG hn
  refine ⟨hp,hG.graph_attains hn hj h he,?_,hG.critical hn hj h he⟩
  intro u A hA
  rw [graph_realize] at hA
  exact hA.compares hn hG.sym (graph_b hj).2 hp (by rw [hG.minimum hn]; positivity)

/-- Theorem A on binary graph tables. Both encodings, NP membership and hardness
are conclusions. -/
theorem theorem_A_complexity :
  GraphConversion ∧
    ∀ u, NPComplete (onGraphs (fun _ _ _ => True)) (onGraphs (switching u .free)) := by
  exact ⟨Timed.graph_conversion, Timed.graph_complete⟩

/-- Corollary 3.2. Symmetric arrows allow arbitrary rational signs. -/
theorem symmetric_complexity :
  NPComplete (onArrows (fun _ _ _ => True)) (onArrows constantProblem) ∧
    ∀ u, NPComplete (onArrows (fun _ _ _ => True)) (onArrows (switching u .free)) := by
  exact ⟨Timed.arrowComplete Timed.staticArrow, fun u => Timed.arrowComplete (Timed.switchArrow u)⟩

/-- Corollary 3.3. Shortest by piece count, with the stated duration in every order. -/
theorem shortest_listed :
  ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n → j ≤ alpha G →
    let L := realize (graphTable G j)
    IsLeast {k | Pieces L .listed .free k} j ∧
      ∀ w : List (Fin n), w.Nodup → w.length = j → Independent G w.toFinset →
        GoodPeriod L .listed .free (graphPeriod G j w) := by
  intro n j G hG hj _ ha
  obtain ⟨w,hw,hl,hi⟩ := independent_size G ha
  exact ⟨⟨⟨graphPeriod G j w,graph_good G hj hw hl hi,by simp [graphPeriod,hl]⟩,
    fun _ hk => graph_min_pieces hG hj hk⟩,fun _ => graph_good G hj⟩

/-- Proposition 3.4. The lower and upper constants may depend on the instance.
One locally finite listed signal attains the free bound on all time intervals. -/
theorem listed_dwell_cost :
  ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n → 2 ≤ alpha G →
    let L := realize (graphTable G j)
    let r := optimal L .listed .free
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      c*Δ^2 ≤ optimal L .listed (.dwell Δ) - r ∧
      optimal L .listed (.dwell Δ) - r ≤ C*Δ^2) ∧
    ∃ A F, ∃ K : ℝ, Admissible L .listed .free A ∧ Concatenated L .listed .free A ∧
      Fundamental A F ∧ 0 < K ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖F s t‖ ≤ K * Real.exp (r*(t-s)) := by
  intro n j G hG hj hjn ha
  have hn : 0 < n := by omega
  dsimp only
  rw [hG.rate hn hj .listed]
  obtain ⟨c,hc,hl⟩ := graph_lower_cost hG hn hj ha
  obtain ⟨w,x,C,S⟩ := graph_scheme hG hn hj
  exact ⟨⟨c,C,hc,S.cp,fun Δ hd hd' => ⟨hl Δ hd hd',S.upper hn hd hd'⟩⟩,S.attained⟩

end OpenLoop
end
