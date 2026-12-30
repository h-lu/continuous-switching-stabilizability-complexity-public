module

public import OpenSwitch.Proofs.Synchronize

/-!
Check guessed denominators and exclude complete scans with an incorrect guess.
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

variable {l j i r : ℕ}

theorem D_dvd (h : i ≤ j) : D i ∣ D j := ⟨_,D_split h⟩

theorem reject (h : Rep z P Q) (hi : 0 < i) (e : ℤ) (he : e = 1 ∨ e = -2)
    (R : Poly) (hp : P = D i*C e+R) (hr : D (i+1) ∣ R) : Dead readNeg z := by
  obtain ⟨S,rfl⟩ := hr
  rw [D_add,D₁] at hp
  apply no_negative h hi (C e+X*S) (by rw [hp]; ring) e (by simp)
  all_goals rcases he with rfl|rfl <;> decide

abbrev encodeNeg := scan 0 1 2
abbrev guessOne := guess (-1)
abbrev finish₂ := readNeg * (readNeg * fixSign)
abbrev finish₃ := readNeg * finish₂
abbrev recover₂ := guessOne * (encodeNeg * finish₂)
abbrev recover₃ := guessOne * (guessOne * (encodeNeg * finish₃))

theorem to_neg (h : Rep z (D r) Q) (hr : 0 < r) (P : Poly) (hq : 1-Q = P) :
    Stage encodeNeg z (Shows P (1+P)) := by
  apply pass_scan h hr 1 (by ring) (by simp) (by decide) (by decide)
  · simp [hq]
  · linear_combination -hq

theorem exact₂ (h : Rep z (-D n) (1-D n)) (hn : 0 < n) : Stage finish₂ z (Period n) :=
  (negative_repeat h hn).next fun _ hy =>
    (negative_repeat hy hn).next fun _ hu => restore hu hn

theorem exact₃ (h : Rep z (-D n) (1-D n)) (hn : 0 < n) : Stage finish₃ z (Period n) :=
  (negative_repeat h hn).next fun _ hy => exact₂ hy hn

theorem fail₂ (h : Rep z (D r-D l-D (2*l)) (1+(D r-D l-D (2*l))))
    (hl : 0 < l) (hr : 0 < r) (hr' : r < 2*l) (he : r ≠ l) : Dead finish₂ z := by
  rcases lt_or_gt_of_ne he with ha|ha
  · apply Trial.stop
    apply reject h hr 1 (.inl rfl) (-D l-D (2*l)) (by rw [map_one]; ring)
    exact dvd_sub (dvd_neg.mpr (D_dvd (by omega))) (D_dvd (by omega))
  · have hh := negative h hl (D (r-l)-1-D l) (by
      rw [show 2*l=l+l by omega,D_add]
      linear_combination D_split ha.le)
      (by simp [cc_D (show 0 < r-l by omega),cc_D hl])
      (D (r-l)-2*D l+D r-D (2*l)) (by ring)
    refine hh.next fun _ hy => Trial.stop ?_ _
    apply reject hy (show 0 < r-l by omega) 1 (.inl rfl)
      (-2*D l+D r-D (2*l)) (by rw [map_one]; ring)
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (D_dvd (by omega)) _)
      (D_dvd (by omega))) (D_dvd (by omega))

theorem recovery₂ (h : Rep z (D (2*l)) (S₂ l)) (hl : 0 < l) :
    Stage recover₂ z (Period (2*l)) := by
  refine (guesses (b := -1) h (by omega)).join (F := fun r => r=l) ?_ (by
    exact iff_of_true trivial ⟨l,⟨hl,by omega⟩,rfl⟩)
  rintro r ⟨hr,hr'⟩ y hy
  refine (to_neg hy hr (D r-D l-D (2*l)) (by
    unfold S₂; rw [mul_comm 2 l,D_mul]; ring)).next fun _ hu => ?_
  by_cases he : r=l
  · subst r
    change Rep _ _ _ at hu
    rw [sub_self,zero_sub,← sub_eq_add_neg] at hu
    exact (exact₂ hu (by omega)).iff (by simp)
  · exact (fail₂ hu hl hr hr' he).weaken he

abbrev rem₃ (l r j : ℕ) := D r+D j-D l-D (2*l)-D (3*l)
abbrev failRem (l r : ℕ) := D r-D (2*l)-D (3*l)

theorem second_correct (h : Rep z (failRem l r) (1+failRem l r)) (hl : 0 < l)
    (hr : l < r) (hr' : r < 3*l) (he : r ≠ 2*l) : Dead finish₃ z := by
  rcases lt_or_gt_of_ne he with ha|ha
  · apply Trial.stop
    apply reject h (show 0 < r by omega) 1 (.inl rfl) (-D (2*l)-D (3*l))
      (by unfold failRem; rw [map_one]; ring)
    exact dvd_sub (dvd_neg.mpr (D_dvd (by omega))) (D_dvd (by omega))
  · have hh := negative h (show 0 < 2*l by omega) (D (r-2*l)-1-D l) (by
      unfold failRem
      rw [show 3*l=2*l+l by omega,D_add]
      linear_combination D_split ha.le)
      (by simp [cc_D (show 0 < r-2*l by omega),cc_D hl])
      (D (r-2*l)-D l+failRem l r) (by ring)
    refine hh.next fun _ hy => Trial.stop ?_ _
    apply reject hy (show 0 < r-2*l by omega) 1 (.inl rfl)
      (-D l+failRem l r) (by rw [map_one]; ring)
    unfold failRem
    exact dvd_add (dvd_neg.mpr (D_dvd (by omega))) (dvd_sub
      (dvd_sub (D_dvd (by omega)) (D_dvd (by omega))) (D_dvd (by omega)))

end Digit
end OpenLoop
end
