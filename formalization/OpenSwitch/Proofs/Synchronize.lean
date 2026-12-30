module

public import OpenSwitch.Proofs.Split

/-!
Distinguish correct and incorrect stopping points of the two synchronization scans.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Digit
open GraphCode GraphCode.Code Relation Polynomial

variable {z t u : FractionZ} {P Q R S a b : Poly} {e : ℤ}

variable {c d g : Script} {U V : FractionZ → Prop} {H : Prop}

variable {l j : ℕ}

abbrev tail₂ (l j : ℕ) := D (j-l)+D j+D l+D l*D j
abbrev tail₃ (l j : ℕ) := D (j-l-l)+D (j-l)+D j+D l+D l*D j

theorem late (h : Rep z (rest l j) (den l j)) (hl : 0 < l) (he : l < j) :
    Stage readLast z (Shows (tail₂ l j) (den l j+tail₂ l j)) ∧
    Stage read₁ z (Shows (tail₂ l j) (den l j)) := by
  have hp : rest l j = D l*(1+D (j-l)+D j) := by
    unfold rest
    linear_combination D_split he.le
  have hr : cc (1+D (j-l)+D j) = 1 := by
    simp [cc_D (show 0 < j-l by omega),cc_D (show 0 < j by omega)]
  have hh : 1+D (j-l)+D j-den l j = tail₂ l j := by unfold tail₂ den; ring
  exact ⟨fourth h hl _ hp hr _ hh,plain h hl _ hp hr _ hh⟩

theorem between (hl : 0 < l) (he : l < j) (ha : j < 2*l) :
    let R := 1+D l+D (l-(j-l))+D l^2
    tail₂ l j = D (j-l)*R ∧ cc R = 1 := by
  constructor
  · unfold tail₂
    linear_combination (1+D l)*D_split he.le + D_split (show j-l ≤ l by omega)
  · simp [cc_D hl,cc_D (show 0 < l-(j-l) by omega)]

theorem beyond (hl : 0 < l) (ha : 2*l < j) :
    let R := 1+D (j-l-l)+D (j-l)+D j
    tail₂ l j = D l*R ∧ cc R = 1 := by
  constructor
  · unfold tail₂
    linear_combination D_split (show l ≤ j by omega) + D_split (show l ≤ j-l by omega)
  · simp [cc_D (show 0 < j-l-l by omega),cc_D (show 0 < j-l by omega),
      cc_D (show 0 < j by omega)]

theorem hit (h : Rep z (D l*(S+1)) S) (hl : 0 < l)
    (hs : cc S = 1) (he : S-1 = D l*(S-D j)) (hj : 0 < j) :
    Stage (read₂*readNeg) z (Shows (D j) S) := by
  refine Trial.next (U := Shows (1-S) S) ?_ fun _ hy => ?_
  · apply pass_scan h hl (S+1) rfl (by simp [hs]) (by decide) (by decide)
    · rw [map_ofNat]; ring
    · ring
  · exact negative hy hl (D j-S) (by linear_combination -he) (by simp [hs,cc_D hj]) _ (by ring)

theorem twice (hl : 0 < l) :
    tail₂ l (2*l) = D l*(S₂ l+1) ∧ den l (2*l)+tail₂ l (2*l) = S₂ l ∧
    S₂ l-1 = D l*(S₂ l-D (2*l)) ∧ cc (S₂ l) = 1 := by
  unfold tail₂ den S₂
  rw [show 2*l-l=l by omega,mul_comm 2 l,D_mul]
  exact ⟨by ring,by ring,by ring,by simp [cc_D hl]⟩

theorem thrice (hl : 0 < l) :
    tail₃ l (3*l) = D l*(S₃ l+1) ∧ den l (3*l)+tail₃ l (3*l) = S₃ l ∧
    S₃ l-1 = D l*(S₃ l-D (3*l)) ∧ cc (S₃ l) = 1 := by
  unfold tail₃ den S₃
  rw [show 3*l-l-l=l by omega,show 3*l-l=l*2 by omega,mul_comm 3 l,D_mul,D_mul]
  exact ⟨by ring,by ring,by ring,by simp [cc_D hl]⟩

theorem middle_fail (h : Rep z (tail₂ l j) (den l j)) (hl : 0 < l) (he : l < j)
    (ha : j < 2*l) : Dead checkEnd z := by
  obtain ⟨hp,hr⟩ := between hl he ha
  let N := D (l-(j-l))+2*D l+D l^2+D l*D j
  refine (fourth h (show 0 < j-l by omega) _ hp hr N (by unfold N den; ring)).next
    fun _ hy => ?_
  apply no_two hy (show 0 < l-(j-l) by omega) (1+D (j-l)*(2+D l+D j))
  · unfold N
    have hh := D_split (show l-(j-l) ≤ l by omega)
    rw [show l-(l-(j-l))=j-l by omega] at hh
    linear_combination (2+D l+D j)*hh
  · simp [cc_D (show 0 < j-l by omega)]

theorem test₂ (h : Rep z (D l) (den l j)) (hl : 0 < l) (hj : 0 < j) :
    Trial sync₂ z (j = 2*l) (Shows (D (2*l)) (S₂ l)) := by
  refine first_two h hl hj fun _ hy => ?_
  rcases lt_trichotomy j l with he|rfl|he
  · exact (early₂ hy hj he).weaken (by omega)
  · exact (no_more hy hj (2+D j) (by unfold rest; ring) (by simp [cc_D hj])).weaken (by omega)
  refine (late hy hl he).1.next fun _ hu => ?_
  rcases lt_trichotomy j (2*l) with ha|rfl|ha
  · exact (no_two hu (show 0 < j-l by omega) _ (between hl he ha).1
      (between hl he ha).2).weaken (by omega)
  · obtain ⟨hp,hq,hs,hc⟩ := twice hl
    change Rep _ _ _ at hu
    rw [hq,hp] at hu
    exact (hit hu hl hc hs hj).iff (by simp)
  · exact (no_two hu hl _ (beyond hl ha).1 (beyond hl ha).2).weaken (by omega)

theorem test₃ (h : Rep z (D l) (den l j)) (hl : 0 < l) (hj : 0 < j) :
    Trial sync₃ z (j = 3*l) (Shows (D (3*l)) (S₃ l)) := by
  refine first_two h hl hj fun _ hy => ?_
  rcases lt_trichotomy j l with he|rfl|he
  · exact (early₃ hy hj he).weaken (by omega)
  · exact (no_more hy hj (2+D j) (by unfold rest; ring) (by simp [cc_D hj])).weaken (by omega)
  refine (late hy hl he).2.next fun _ hu => ?_
  rcases lt_trichotomy j (2*l) with ha|rfl|ha
  · exact (middle_fail hu hl he ha).weaken (by omega)
  · exact (no_more hu hl _ (twice hl).1 (by simp [(twice hl).2.2.2])).weaken (by omega)
  obtain ⟨hp,hr⟩ := beyond hl ha
  refine (fourth hu hl _ hp hr (tail₃ l j) (by unfold den tail₃; ring)).next fun _ hv => ?_
  rcases lt_trichotomy j (3*l) with hb|rfl|hb
  · apply Trial.weaken _ (by omega)
    apply no_two hv (show 0 < j-l-l by omega)
      (1+D l+D l^2+D (l-(j-l-l))*(1+D j))
    · unfold tail₃
      linear_combination D_split he.le + (1+D l)*D_split (show l ≤ j-l by omega) +
        (1+D j)*D_split (show j-l-l ≤ l by omega)
    · simp [cc_D hl,cc_D (show 0 < l-(j-l-l) by omega)]
  · obtain ⟨hp',hq,hs,hc⟩ := thrice hl
    change Rep _ _ _ at hv
    rw [hq,hp'] at hv
    exact (hit hv hl hc hs hj).iff (by simp)
  · apply Trial.weaken _ (by omega)
    apply no_two hv hl (1+D (j-l-l-l)+D (j-l-l)+D (j-l)+D j)
    · unfold tail₃
      linear_combination D_split he.le + D_split (show l ≤ j-l by omega) +
        D_split (show l ≤ j-l-l by omega)
    · simp [cc_D hj,cc_D (show 0 < j-l-l-l by omega),cc_D (show 0 < j-l-l by omega),
        cc_D (show 0 < j-l by omega)]

end Digit
end OpenLoop
end
