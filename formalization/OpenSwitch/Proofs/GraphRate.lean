module

public import OpenSwitch.Proofs.GraphMin
/-! Graph thresholds and the critical case. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {G : Graph n} {S : Finset (Fin n)} {j k : ℕ}

theorem graph_realize (G : Graph n) (j : ℕ) :
    realize (graphTable G j) = arrows (realMat (graphM G)) 1 (graphB j) := by
  funext i
  simp only [realize,graphTable,realMat_arrow,arrows,Rat.cast_one]
  congr 1
  funext k
  simp [unit,apply_ite]

theorem graph_cast (j : ℕ) : (graphB j : ℝ) = 1/((j:ℝ)-1) := by
  simp [graphB]

theorem graph_b (hj : 2 ≤ j) : 0 < (graphB j : ℝ) ∧ (graphB j : ℝ) ≤ 1 := by
  rw [graph_cast]
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  have h' : 0 < (j:ℝ)-1 := by linarith
  exact ⟨by positivity, (div_le_iff₀ h').mpr (by linarith)⟩

theorem graph_threshold (hj : 2 ≤ j) (hk : 0 < k) :
    1/(k:ℝ) < (graphB j : ℝ) ↔ j ≤ k := by
  rw [graph_cast,one_div_lt_one_div (by exact_mod_cast hk : (0:ℝ) < k)
    (by have h : (2:ℝ) ≤ j := by exact_mod_cast hj
        linarith : 0 < (j:ℝ)-1),sub_lt_iff_lt_add]
  norm_cast
  exact Nat.lt_succ_iff

theorem Simple.test (hG : Simple G) (hn : 0 < n) (hj : 2 ≤ j) :
    (Static (realize (graphTable G j)) ↔ j ≤ alpha G) ∧
    ∀ u, Stable (realize (graphTable G j)) u .free ↔ j ≤ alpha G := by
  obtain ⟨hb,hb'⟩ := graph_b hj
  have ht := arrow_test hn hG.sym hb' hb
  rw [hG.minimum hn,one_mul,graph_threshold hj (alpha_pos G hn)] at ht
  rw [graph_realize]; exact ht

theorem Simple.rate (hG : Simple G) (hn : 0 < n) (hj : 2 ≤ j) (u : Control) :
    optimal (realize (graphTable G j)) u .free = graphRate G j := by
  obtain ⟨p,hp⟩ := minimizer_exists hn (realMat (graphM G))
  rw [graph_realize,graphRate,← hG.minimum hn]
  exact (arrow_optimal hn hG.sym (graph_b hj).2 hp
    (by rw [hG.minimum hn]; positivity)).2.2 u

theorem Simple.graph_attains (hG : Simple G) (hn : 0 < n) (hj : 2 ≤ j)
    (h : Independent G S) (hs : S.card = alpha G) :
    AttainedBy (realize (graphTable G j)) (arrow (realMat (graphM G)) 1 (graphB j) (massOn S))
      (graphRate G j) := by
  rw [graph_realize,graphRate,← hG.minimum hn]
  exact (arrow_optimal hn hG.sym (graph_b hj).2 (h.minimizer hs hG hn)
    (by rw [hG.minimum hn]; positivity)).2.1

theorem Simple.critical (hG : Simple G) (hn : 0 < n) (hj : 2 ≤ j)
    (h : Independent G S) (hs : S.card = alpha G) (he : alpha G = j-1) :
    let b : ℝ := graphB j
    graphRate G j = 0 ∧ ∀ t : ℝ, 0 ≤ t →
      flow (arrow (realMat (graphM G)) 1 b (massOn S)) t (Fin.last n) (Fin.last n) =
        (1 + b * Real.exp (-(1+b)*t))/(1+b) := by
  obtain ⟨hb,hb'⟩ := graph_b hj
  have he' : 1/(alpha G:ℝ) = (graphB j:ℝ) := by
    rw [he,Nat.cast_sub (by omega),Nat.cast_one,graph_cast]
  constructor
  · rw [graphRate,he']
    simpa using root_boundary hb' hb
  · obtain ⟨z,y,hz,hy,H⟩ := const_path hG.sym 1 (graphB j) (h.minimizer hs hG hn).1
    intro t ht
    rw [← (H t ht).2]
    exact (H t ht).1.boundary ht hz hy hb (by rw [h.mass,hs,he'])

end OpenLoop
end
