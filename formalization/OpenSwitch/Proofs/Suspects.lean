module

public import OpenSwitch.Proofs.Crossing

/-!
Detect intervals that can contain a root using signs of derivatives and bound the possible
critical roots.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


open Polynomial

def jet (d : ℕ) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :=
  takeCoeff d (fun t => f (t+x)) k

def suspect (d : ℕ) (f : ℝ → ℝ) (x h : ℚ) :=
  ∃ k : Fin (d+1), crosses (jet d f x k) (jet d f (↑x + ↑h) k)
def criticalRoots (d : ℕ) (p : Uni) :=
  (Finset.range (d+1)).biUnion fun k => ((hasseDeriv k p).roots.toFinset)

variable {f : ℝ → ℝ} {p : Uni} {x h : ℚ}

theorem jet_eq (hp : p.natDegree ≤ d) (he : ∀ t, p.eval t = f t) (r : ℝ) (k : ℕ) :
    jet d f r k = (taylor r p).coeff k := by
  have hh : (fun t => f (t+r)) = fun t => (taylor r p).eval t := by
    ext t; simp [taylor_apply,he]
  rw [jet,hh,extract_coeff (by rwa [natDegree_taylor])]

theorem suspect_of_root (hf : Line d f) (hn : ∃ t, f t ≠ 0) (hh : 0 < h) {z : ℝ}
    (hz : z ∈ Icc (x:ℝ) (↑x+↑h)) (he : f z = 0) : suspect d f x h := by
  obtain ⟨p,hp,he'⟩ := hf
  obtain ⟨t,ht⟩ := hn
  have hne : p ≠ 0 := fun e => ht (by rw [← he',e,eval_zero])
  obtain ⟨k,hk,hk'⟩ := root_crossing hne hp (by simp [hh] : (x:ℝ) < ↑x+↑h) hz
    ((he' z).trans he)
  exact ⟨⟨k,Nat.lt_succ_of_le hk⟩,by rw [jet_eq hp he',jet_eq hp he']; exact hk'⟩

theorem root_of_suspect (hp : p.natDegree ≤ d) (he : ∀ t, p.eval t = f t)
    (hh : 0 < h) (hs : suspect d f x h) :
    ∃ z ∈ criticalRoots d p, z ∈ Icc (x:ℝ) (↑x+↑h) := by
  obtain ⟨k,hk⟩ := hs
  rw [jet_eq hp he,jet_eq hp he,taylor_coeff,taylor_coeff] at hk
  obtain ⟨ha,z,hz,hz'⟩ := crosses_root hk (by simp [hh.le])
  exact ⟨z,Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr k.2,
    Multiset.mem_toFinset.mpr ((mem_roots ha).mpr hz')⟩,hz⟩

theorem critical_bound (hp : p.natDegree ≤ d) : (criticalRoots d p).card ≤ (d+1)*d := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ d ?_).trans (by simp))
  intro j _
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_hasseDeriv_le ..).trans ((Nat.sub_le ..).trans hp)))

end Decision
end OpenLoop
end
