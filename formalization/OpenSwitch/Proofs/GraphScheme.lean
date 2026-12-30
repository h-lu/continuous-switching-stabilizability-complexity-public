module

public import OpenSwitch.Proofs.DwellLower
public import OpenSwitch.Proofs.SymmetricProduct

/-! A positive common vector for the normalized symmetric word estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {G : Graph n} {S : Finset (Fin n)} {j : ℕ}

theorem Independent.dominates (h : Independent G S) (hs : S.card = alpha G) (hG : Simple G)
    (i : Fin n) : ∃ k ∈ S, i = k ∨ G i k = true := by
  by_contra! hn
  have hi : i ∉ S := fun hi => (hn i hi).1 rfl
  have ha : Independent G (insert i S) := by
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with hai|ha' <;>
      rcases Finset.mem_insert.mp hb with hbi|hb'
    · exact (hne (hai.trans hbi.symm)).elim
    · rw [hai]; simpa using (hn b hb').2
    · rw [hbi,hG.2]; simpa using (hn a ha').2
    · exact h a ha' b hb' hne
  have hh := ha.le_alpha
  rw [Finset.card_insert_of_notMem hi,hs] at hh
  omega

theorem Independent.mass_pos (h : Independent G S) (hs : S.card = alpha G) (hG : Simple G)
    (i : Fin n) : 0 < (realMat (graphM G)).mulVec (massOn S) i := by
  obtain ⟨k,hk,he⟩ := h.dominates hs hG i
  have hc := Finset.card_pos.mpr (show S.Nonempty from ⟨k,hk⟩)
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_pos' (fun l _ => mul_nonneg (graph_entry _ _ _).1 ((mass_simplex hc).1 l))
  exact ⟨k,Finset.mem_univ _,by rw [real_graphM,ite_eq_left he,one_mul,massOn,ite_eq_left hk]; positivity⟩

theorem graph_scheme (hG : Simple G) (hn : 0 < n) (hj : 2 ≤ j) :
    ∃ w x C, Dwell.Scheme (realize (graphTable G j)) (graphRate G j) w x C := by
  obtain ⟨w,hw,hl,hi⟩ := independent_size G le_rfl
  have hs := (List.toFinset_card_of_nodup hw).trans hl
  have hp := (hi.minimizer hs hG hn).1
  let b : ℝ := graphB j
  let r := graphRate G j
  let M := realMat (graphM G)
  let p := massOn w.toFinset
  let x := arrowVec (M.mulVec p) (1+r)
  have hq : quad M p = 1/(alpha G:ℝ) := hi.mass.trans (by rw [hs])
  have hh : (0:ℝ) < 1/(alpha G:ℝ) := one_div_pos.mpr (by exact_mod_cast alpha_pos G hn)
  have hr : -b < r := root_gt (graph_b hj).2 hh
  have hu : 0 < 1+r := by linarith [show b ≤ 1 from (graph_b hj).2]
  rw [graph_realize]
  refine ⟨w,x,Dwell.make_scheme _ hw (hl.symm ▸ alpha_pos G hn) (graph_metzler _ _) ?_ ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [x,arrowVec_last]; exact hu
    | cast k => simp only [x,arrowVec_cast]; exact hi.mass_pos hs hG k
  · rw [translate_arrows,mix_arrows hp]
    ext i
    cases i using Fin.lastCases with
    | last =>
      rw [arrow_last]
      simp only [x,arrowVec_front,arrowVec_last,Pi.zero_apply]
      change quad M p - (b+r)*(1+r) = 0
      rw [hq,add_comm b,add_comm (1:ℝ),mul_comm (r+b)]
      exact sub_eq_zero.mpr (root_eq hh.le).symm
    | cast k =>
      rw [arrow_top]
      simp only [x,arrowVec_cast,arrowVec_last,M,p,r,Pi.zero_apply]
      ring

end OpenLoop
end
