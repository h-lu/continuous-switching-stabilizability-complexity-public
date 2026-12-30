module

public import OpenSwitch.Proofs.ConeNearest

/-!
Relate a uniform gain witness to the exponent after adjoining a symmetric rank-one return.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace ConeProof

variable {K : Set (Vec d)} {L : Family m d} {u : Control}

theorem extend [NeZero d] (hw : ConeWitness L) (u : Control) : SymmetricExtension L u := by
  obtain ⟨p,hp,hg⟩ := hw
  have he : gain p 1 p = 1 := by rw [gain_one,dot_sq,hp,one_pow]
  refine ⟨p,hp,?_⟩
  rw [show outer p p - 1 = back 1 p p by rw [back,one_smul]]
  exact le_antisymm (((Allowed.last L (back 1 p p) u).optimal_le (Nat.succ_pos _) .free).trans_eq
    (back_critical he)) (Hold.nonnegative_of_no (Nat.succ_pos _)
      (return_obstructs he zero_lt_one hg) (c := .free) trivial _)

theorem original [NeZero d] (hm : 0 < m) (hs : SymmetricExtension L u) : 0 ≤ optimal L u .free := by
  obtain ⟨p,_,hp⟩ := hs
  by_contra! hn
  obtain ⟨w,hw,ht,he⟩ := (stable_iff_norm hm (c := .free) trivial).mp
    ((stable_iff_optimal hm (c := .free) trivial).mpr hn)
  have hh := (stable_iff_optimal (Nat.succ_pos _) (c := .free) trivial).mp
    ((hw.append_mode (outer p p - 1)).norm_stable ht he)
  exact (ne_of_lt hh) hp

theorem obstruction (hm : 0 < m) (hd : 0 < d) (hk : ProperCone K) (hp : Preserves L K)
    (u : Control) :
    (0 ≤ optimal L u .free ↔ ConeWitness L) ∧
    (0 ≤ optimal L u .free ↔ SymmetricExtension L u) := by
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨⟨witness hm hk hp,fun h => original hm (extend h _)⟩,
    ⟨fun h => extend (witness hm hk hp h) _,original hm⟩⟩

end ConeProof

end OpenLoop
end
