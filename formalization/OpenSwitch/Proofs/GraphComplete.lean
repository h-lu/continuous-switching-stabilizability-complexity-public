module

public import OpenSwitch.Proofs.GraphCheck
public import OpenSwitch.Proofs.QueryGraph

/-!
Reduce arbitrary bounded verification to a graph table and prove both directions on encoded
inputs.

The reduction starts with an arbitrary polynomial verification time and finite machine
alphabet. The conflict graph has one part per position of the local constraint system. An
independent set meeting every part specifies an accepting computation, and every accepting
computation supplies such a set.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Tableau

def graphReductions (D P : Lang) :=
  ∀ {n j : ℕ} (G : Graph n), Simple G → 2 ≤ j → j ≤ n →
    D (encode (graphTable G j)) ∧ (j ≤ alpha G ↔ P (encode (graphTable G j)))

theorem graphHard {D P : Lang} (h : graphReductions D P) (L : Lang) (hl : InNP L) :
    Karp L D P := by
  obtain ⟨p,v,⟨H,hΓ⟩,hv⟩ := hl
  let _ : ∀ k, Finite (H.tm.Γ k) := hΓ
  let _ : Fintype (Tile H.tm) := Fintype.ofFinite _
  let q := query H p
  let f := fun s => encode (graphTable (q s).graph (q s).count)
  have hs := Works.self Bits
  have hf : Works write f := ((graphTime H p hs).table (countTime H p hs)).encode
  refine ⟨f,hf.poly,fun s => ?_⟩
  obtain ⟨hd,hp⟩ := h (q s).graph (q s).simple (q s).count_ge (q s).count_le
  exact ⟨hd,(hv s).trans ((query_correct H p s).symm.trans ((q s).alpha_iff.symm.trans hp))⟩

theorem onGraphs_subset (P : Problem) (w : Bits) (h : onGraphs P w) : language P w := by
  obtain ⟨n,j,G,_,hj,hn,he,hp⟩ := h
  exact ⟨n,n+1,graphTable G j,by omega,Nat.succ_pos _,he,hp⟩

theorem onArrows_subset (P : Problem) (w : Bits) (h : onArrows P w) : language P w := by
  obtain ⟨n,M,a,b,hn,_,_,_,he,hp⟩ := h
  exact ⟨n,n+1,array M a b,hn,Nat.succ_pos _,he,hp⟩

theorem graph_complete (u : Control) :
    NPComplete (onGraphs (fun _ _ _ => True)) (onGraphs (switching u .free)) := by
  refine ⟨?_,graph_NP _,graphHard ?_⟩
  · rintro b ⟨n,j,G,hg,hj,hn,he,_⟩
    exact ⟨n,j,G,hg,hj,hn,he,trivial⟩
  · intro n j G hg hj hn
    have hp : 0 < n := by omega
    have he := (hg.test hp hj).2 u
    refine ⟨⟨n,j,G,hg,hj,hn,rfl,trivial⟩,fun ha =>
      ⟨n,j,G,hg,hj,hn,rfl,he.mpr ha⟩,fun ha => ?_⟩
    exact he.mp ((language_encode _ _ hp (Nat.succ_pos _)).mp (onGraphs_subset _ _ ha))

end OpenLoop.Timed
end
