module

public import OpenSwitch.Proofs.Markers

/-!
Distinguish the valid denominator split from early guesses by analyzing the synchronization
tests.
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

@[simp] theorem cc_two : cc 2 = 2 := map_ofNat _ _
@[simp] theorem cc_three : cc 3 = 3 := map_ofNat _ _

theorem D_split (h : j ≤ l) : D l = D j * D (l-j) := by
  rw [← D_add,Nat.add_sub_of_le h]

abbrev den (l j : ℕ) := 1-D l-D l*D j
abbrev rest (l j : ℕ) := D j+D l+D l*D j
abbrev checkEnd := readLast * (read₂ * readNeg)
abbrev checkMore := read₁ * checkEnd
abbrev sync₂ := read₁ * (read₁ * checkEnd)
abbrev sync₃ := read₁ * (read₁ * checkMore)
abbrev S₂ (l : ℕ) := 1+D l+D l^2
abbrev S₃ (l : ℕ) := 1+D l+D l^2+D l^3

theorem first_two (h : Rep z (D l) (den l j)) (hl : 0 < l) (hj : 0 < j)
    (hh : ∀ y, Rep y (rest l j) (den l j) → Trial c y H U) : Trial (read₁*(read₁*c)) z H U := by
  have h₁ : Stage read₁ z (Shows (D l*(1+D j)) (den l j)) := by
    apply pass_scan h hl 1 (by ring) (by simp) (by decide) (by decide)
    · rw [map_one]; unfold den; ring
    · ring
  refine h₁.next fun y hy => Trial.next (U := Shows (rest l j) (den l j)) ?_ hh
  apply pass_scan hy hl (1+D j) rfl (by simp [cc_D hj]) (by decide) (by decide)
  · rw [map_one]; unfold den rest; ring
  · ring

theorem fourth (h : Rep z P Q) (hl : 0 < l) (R : Poly) (hp : P = D l*R)
    (hr : cc R = 1) (S : Poly) (he : R-Q = S) :
    Stage readLast z (Shows S (Q+S)) := by
  apply pass_scan h hl R hp hr (by decide) (by decide)
  · simp [he]
  · ring

theorem plain (h : Rep z P Q) (hl : 0 < l) (R : Poly) (hp : P = D l*R)
    (hr : cc R = 1) (S : Poly) (he : R-Q = S) : Stage read₁ z (Shows S Q) := by
  apply pass_scan h hl R hp hr (by decide) (by decide)
  · simp [he]
  · ring

theorem negative (h : Rep z P Q) (hl : 0 < l) (R : Poly) (hp : P = D l*R)
    (hr : cc R = -1) (S : Poly) (he : R+Q = S) : Stage readNeg z (Shows S Q) := by
  apply pass_scan h hl R hp hr (by decide) (by decide)
  · simp [he]
  · ring

theorem no_two (h : Rep z P Q) (hl : 0 < l) (R : Poly) (hp : P = D l*R)
    (hr : cc R = 1) : Dead (read₂*readNeg) z :=
  (fail_scan h hl R hp hr (by decide) (by decide) (by decide) (by decide)).stop _

theorem no_negative (h : Rep z P Q) (hl : 0 < l) (R : Poly) (hp : P = D l*R)
    (e : ℤ) (hr : cc R = e) (hne : e ≠ 0) (hb : |e| ≤ 3) (hn : e ≠ -1) : Dead readNeg z :=
  fail_scan h hl R hp hr hne hb (by decide) hn

theorem no_more (h : Rep z P Q) (hl : 0 < l) (R : Poly) (hp : P = D l*R)
    (hr : cc R = 2) : Dead (scan 0 1 b * c) z :=
  (fail_scan h hl R hp hr (by decide) (by decide) (by decide) (by decide)).stop _

abbrev tail₁ (l j : ℕ) := D (l-j)+2*D l+D l*D j

theorem early₁ (h : Rep z (rest l j) (den l j)) (hj : 0 < j) (he : j < l) :
    Stage readLast z (Shows (tail₁ l j) (den l j+tail₁ l j)) ∧
    Stage read₁ z (Shows (tail₁ l j) (den l j)) := by
  have hp : rest l j = D j*(1+D (l-j)+D l) := by
    unfold rest
    linear_combination D_split he.le
  have hr : cc (1+D (l-j)+D l) = 1 := by
    simp [cc_D (show 0 < l-j by omega),cc_D (show 0 < l by omega)]
  have hh : 1+D (l-j)+D l-den l j = tail₁ l j := by unfold tail₁ den; ring
  exact ⟨fourth h hj _ hp hr _ hh,plain h hj _ hp hr _ hh⟩

theorem tail₁_form (he : j < l) :
    tail₁ l j = D (l-j)*(1+2*D j+D j^2) := by
  unfold tail₁
  linear_combination (2+D j) * D_split he.le

theorem early₂ (h : Rep z (rest l j) (den l j)) (hj : 0 < j) (he : j < l) :
    Dead checkEnd z := by
  refine (early₁ h hj he).1.next fun _ hy => ?_
  exact no_two hy (show 0 < l-j by omega) _ (tail₁_form he) (by simp [cc_D hj])

abbrev exc (l j : ℕ) := D (l-j)+D l-3*D j-2*D j^2

theorem exceptional (h : Rep z (exc l j) Q) (hj : 0 < j) (he : j < l) : Dead readNeg z := by
  have ht := D_split he.le
  rcases lt_trichotomy (2*j) l with ha|ha|ha
  · apply no_negative h hj (D (l-j-j)*(1+D j)-3-2*D j) _ (-3)
    · simp [cc_D hj,cc_D (show 0 < l-j-j by omega)]
    · decide
    · decide
    · decide
    · unfold exc
      linear_combination ht + (1+D j) * D_split (show j ≤ l-j by omega)
  · apply no_negative h hj (-2-D j) _ (-2)
    · simp [cc_D hj]
    · decide
    · decide
    · decide
    · unfold exc
      rw [show l-j=j by omega,show l=j+j by omega,D_add]; ring
  · apply no_negative h (show 0 < l-j by omega)
      (1+D j-D (j-(l-j))*(3+2*D j)) _ 1
    · simp [cc_D hj,cc_D (show 0 < j-(l-j) by omega)]
    · decide
    · decide
    · decide
    · unfold exc
      linear_combination ht - (3+2*D j)* D_split (show l-j ≤ j by omega)

theorem early₃ (h : Rep z (rest l j) (den l j)) (hj : 0 < j) (he : j < l) :
    Dead checkMore z := by
  refine (early₁ h hj he).2.next fun _ hy => ?_
  let N := 2*D j+D j^2+D l+D l*D j
  refine (fourth hy (show 0 < l-j by omega) _ (tail₁_form he) (by simp [cc_D hj]) N
    (by unfold N den; ring)).next fun _ hu => ?_
  refine Trial.next (U := Shows (exc l j) (den l j+N)) ?_ (fun _ hv => exceptional hv hj he)
  apply pass_scan hu hj (2+D j+D (l-j)+D l) _ (by
    simp [cc_D hj,cc_D (show 0 < l-j by omega),cc_D (show 0 < l by omega)]) (by decide) (by decide)
  · simp only [map_ofNat]; unfold exc N den; ring
  · ring
  · unfold N
    linear_combination D_split he.le

end Digit
end OpenLoop
end
