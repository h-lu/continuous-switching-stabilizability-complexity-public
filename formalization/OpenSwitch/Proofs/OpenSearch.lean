module

public import OpenSwitch.Proofs.Samples

/-!
Search the open region recursively by projections and lifting, with separate soundness and
completeness.

No exact degree or first nonzero coefficient has to be identified algorithmically. Each branch
tests the lifted point in the original region, which gives soundness. For completeness choose a
good pair of indices, use density to avoid its exceptional set, then apply the induction
hypothesis in one lower dimension.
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


/-- Recursion in the number of parameters, with all possible degree and coefficient indices.
Only a successful test of the original region can produce acceptance. -/
def search : (n d : ℕ) → (Vec n → ℝ) → Set (Vec n) → Prop
  | 0, _, _, V => 0 ∈ V
  | n+1, d, F, V => ∃ a : Fin (d+2+1), ∃ k : Fin (distBound (d+2)+1),
    search n (projBound (d+2)) (project (d+2) a k F) (descend (d+2) a k F V)

theorem search_sound {F : Vec n → ℝ} {V : Set (Vec n)} (h : search n d F V) :
    V.Nonempty := by
  induction n generalizing d with
  | zero => exact ⟨0,h⟩
  | succ n ih =>
    obtain ⟨a,k,hs⟩ := h
    obtain ⟨y,_,t,_,ht⟩ := ih hs
    exact ⟨_,ht⟩

theorem search_iff {F : Vec n → ℝ} {V : Set (Vec n)} (hf : Regular d F) (hv : Region F V) :
    search n d F V ↔ V.Nonempty := by
  refine ⟨search_sound,?_⟩
  intro hn
  induction n generalizing d with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    rw [Subsingleton.elim x 0] at hx
    exact hx
  | succ n ih =>
    obtain ⟨a,k,h⟩ := good_exists hf (hn.mono hv.2.1)
    refine ⟨⟨a,Nat.lt_succ_of_le h.le⟩,⟨k,Nat.lt_succ_of_le h.coeff⟩,?_⟩
    change search n _ (project _ a k F) (descend (d+2) a k F V)
    rw [h.descend_eq hf hv]
    exact ih (hf.projected h.le k) (h.region hf hv) (h.hit hf hv hn)

end Decision
end OpenLoop
end
