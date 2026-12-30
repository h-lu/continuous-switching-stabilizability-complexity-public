module

public import OpenSwitch.Proofs.Recovery

/-!
Justify recovery of the periodic denominator for the division routine involving three.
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

variable {l j r : ℕ}

theorem above (h : Rep z (rem₃ l r j) (1+rem₃ l r j)) (hl : 0 < l) (hj : l < j)
    (hr : j < r) (ht : r < 3*l) : Dead finish₃ z := by
  let M := rem₃ l r j
  have hh := negative h hl (D (r-l)+D (j-l)-1-D l-D (2*l)) (by
    unfold rem₃
    have h₂ : D (2*l) = D l*D l := by rw [show 2*l=l+l by omega,D_add]
    have h₃ : D (3*l) = D l*D (2*l) := by rw [show 3*l=l+2*l by omega,D_add]
    linear_combination D_split (show l ≤ r by omega) + D_split hj.le - h₂ - h₃)
    (by simp [cc_D (show 0 < r-l by omega),cc_D (show 0 < j-l by omega),cc_D hl,
      cc_D (show 0 < 2*l by omega)])
    (D (r-l)+D (j-l)-D l-D (2*l)+M) (by unfold M; ring)
  refine hh.next fun _ hy => ?_
  rcases lt_trichotomy j (2*l) with ha|ha|ha
  · apply Trial.stop
    apply reject hy (show 0 < j-l by omega) 1 (.inl rfl) (D (r-l)-D l-D (2*l)+M)
      (by rw [map_one]; ring)
    unfold M rem₃
    exact dvd_add (dvd_sub (dvd_sub (D_dvd (by omega)) (D_dvd (by omega)))
      (D_dvd (by omega))) (dvd_sub (dvd_sub (dvd_sub
        (dvd_add (D_dvd (by omega)) (D_dvd (by omega))) (D_dvd (by omega)))
        (D_dvd (by omega))) (D_dvd (by omega)))
  · have hm : M = D r-D l-D (3*l) := by unfold M rem₃; rw [ha]; ring
    have h₂ : D (2*l) = D l*D l := by rw [show 2*l=l+l by omega,D_add]
    have h₃ : D (3*l) = D l*D (2*l) := by rw [show 3*l=l+2*l by omega,D_add]
    have hr₁ : D (r-l) = D l*D (r-2*l) := by
      rw [D_split (show l ≤ r-l by omega),show r-l-l=r-2*l by omega]
    have ht' := negative hy hl (D (r-2*l)-D l+D (r-l)-1-D (2*l)) (by
      rw [show j-l=l by omega,hm]
      linear_combination hr₁ - h₂ + D_split (show l ≤ r by omega) - h₃)
      (by simp [cc_D (show 0 < r-2*l by omega),cc_D (show 0 < r-l by omega),cc_D hl,
        cc_D (show 0 < 2*l by omega)])
      (D (r-2*l)-D l+D (r-l)-D (2*l)+M) (by unfold M; ring)
    refine ht'.next fun _ hu => Trial.stop ?_ _
    apply reject hu (show 0 < r-2*l by omega) 1 (.inl rfl)
      (-D l+D (r-l)-D (2*l)+M) (by rw [map_one]; ring)
    rw [hm]
    exact dvd_add (dvd_sub (dvd_add (dvd_neg.mpr (D_dvd (by omega))) (D_dvd (by omega)))
      (D_dvd (by omega))) (dvd_sub (dvd_sub (D_dvd (by omega)) (D_dvd (by omega)))
      (D_dvd (by omega)))
  · apply Trial.stop
    apply reject hy hl (-2) (.inr rfl)
      (D (r-l)+D (j-l)-D (2*l)+D r+D j-D (2*l)-D (3*l))
      (by rw [map_neg,map_ofNat]; unfold M rem₃; ring)
    exact dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_sub (dvd_add
      (D_dvd (by omega)) (D_dvd (by omega))) (D_dvd (by omega)))
      (D_dvd (by omega))) (D_dvd (by omega))) (D_dvd (by omega))) (D_dvd (by omega))

theorem recover_guessed (h : Rep z (rem₃ l r j) (1+rem₃ l r j)) (hl : 0 < l)
    (hj : 0 < j) (hr : j < r) (ht : r < 3*l) :
    Trial finish₃ z (r=2*l ∧ j=l) (Period (3*l)) := by
  rcases lt_trichotomy j l with ha|ha|ha
  · apply Trial.weaken _ (by omega)
    apply Trial.stop
    apply reject h hj 1 (.inl rfl) (D r-D l-D (2*l)-D (3*l))
      (by unfold rem₃; rw [map_one]; ring)
    exact dvd_sub (dvd_sub (dvd_sub (D_dvd (by omega)) (D_dvd (by omega)))
      (D_dvd (by omega))) (D_dvd (by omega))
  · rw [show rem₃ l r j = failRem l r by rw [ha]; unfold rem₃ failRem; ring] at h
    by_cases he : r = 2*l
    · rw [show failRem l r = -D (3*l) by unfold failRem; rw [he]; ring,
        ← sub_eq_add_neg] at h
      exact (exact₃ h (by omega)).iff (by simp [ha,he])
    · exact (second_correct h hl (by omega) ht he).weaken (by omega)
  · exact (above h hl ha hr ht).weaken (by omega)

theorem recovery₃ (h : Rep z (D (3*l)) (S₃ l)) (hl : 0 < l) :
    Stage recover₃ z (Period (3*l)) := by
  refine (guesses (b := -1) h (by omega)).join (F := fun r => r=2*l ∧ l<r) ?_ (by
    exact iff_of_true trivial ⟨2*l,⟨by omega,by omega⟩,rfl,by omega⟩)
  rintro r ⟨hr,ht⟩ _ hy
  refine (guesses (b := -1) hy hr).join (F := fun j => r=2*l ∧ j=l) ?_ ?_
  · rintro j ⟨hj,hjr⟩ _ hu
    refine (to_neg hu hj (rem₃ l r j) ?_).next fun _ hv => recover_guessed hv hl hj hjr ht
    unfold S₃ rem₃
    rw [mul_comm 2 l,mul_comm 3 l,D_mul,D_mul]; ring
  · constructor
    · rintro ⟨he,hle⟩
      exact ⟨l,⟨hl,hle⟩,he,rfl⟩
    · rintro ⟨_,⟨_,_⟩,_,_⟩
      omega

end Digit
end OpenLoop
end
