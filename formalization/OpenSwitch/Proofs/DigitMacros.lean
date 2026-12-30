module

public import OpenSwitch.Proofs.RecoverThird

/-!
Implement the two integer ratios by digit routines with exact inputs, outputs and prefix
bounds.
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

abbrev ratio₂ := cutoff 12 * (guessOne * (sync₂ * recover₂))
abbrev ratio₃ := cutoff 12 * (guessOne * (sync₃ * recover₃))

def macroCode : NumberOp → Script
  | .inc => increase
  | .residue k r => residue k r
  | .twoThirds => ratio₂
  | .threeQuarters => ratio₃

theorem guess_den {l : ℕ} (h : Rep z (D l) (1-D n+(-1)*D l)) (hl : l < n) :
    Rep z (D l) (den l (n-l)) := by
  rw [show 1-D n+(-1)*D l = den l (n-l) by
    unfold den; linear_combination -D_split hl.le] at h
  exact h

theorem fraction₂ (h : Period n z) (hn : 0 < n) :
    Trial ratio₂ z (12 < n ∧ 3 ∣ n) (Period (2*(n/3))) := by
  refine (test_cutoff h hn 12).cont fun _ _ hy => ?_
  refine (guesses (b := -1) hy hn).join (F := fun l => n-l=2*l) ?_ ?_
  · rintro l ⟨hl,ht⟩ _ hu
    have hs := test₂ (guess_den hu ht) hl (by omega)
    refine (Trial.cont (K := True) (V := Period (2*(n/3))) hs ?_).iff (by simp)
    intro he v hv
    rw [show n/3=l by omega]
    exact recovery₂ hv hl
  · constructor
    · intro h₃
      exact ⟨n/3,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨_,⟨_,_⟩,_⟩
      omega

theorem fraction₃ (h : Period n z) (hn : 0 < n) :
    Trial ratio₃ z (12 < n ∧ 4 ∣ n) (Period (3*(n/4))) := by
  refine (test_cutoff h hn 12).cont fun _ _ hy => ?_
  refine (guesses (b := -1) hy hn).join (F := fun l => n-l=3*l) ?_ ?_
  · rintro l ⟨hl,ht⟩ _ hu
    have hs := test₃ (guess_den hu ht) hl (by omega)
    refine (Trial.cont (K := True) (V := Period (3*(n/4))) hs ?_).iff (by simp)
    intro he v hv
    rw [show n/4=l by omega]
    exact recovery₃ hv hl
  · constructor
    · intro h₄
      exact ⟨n/4,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨_,⟨_,_⟩,_⟩
      omega

theorem simulate (a : NumberOp) (h : Period n z) (hn : 0 < n) :
    ∃ r, (∀ y, numberMove a n y ↔ numberMove a n r ∧ y=r) ∧
      (numberMove a n r → 0 < r) ∧ Trial (macroCode a) z (numberMove a n r) (Period r) := by
  cases a with
  | inc =>
    exact ⟨n+1,by simp [numberMove],by omega,(increment h hn).iff (by simp [numberMove])⟩
  | residue k r =>
    exact ⟨n,by simp [numberMove,and_assoc],fun _ => hn,
      (test_residue h hn k r).iff (by simp [numberMove])⟩
  | twoThirds =>
    exact ⟨2*(n/3),by intro y; unfold numberMove; omega,by unfold numberMove; omega,
      (fraction₂ h hn).iff (by unfold numberMove; omega)⟩
  | threeQuarters =>
    exact ⟨3*(n/4),by intro y; unfold numberMove; omega,by unfold numberMove; omega,
      (fraction₃ h hn).iff (by unfold numberMove; omega)⟩

theorem macro_out (a : NumberOp) (h : Period n z) (hn : 0 < n)
    (ht : Run digitMove (macroCode a) z t) :
    ∃ r, numberMove a n r ∧ 0 < r ∧ Period r t := by
  obtain ⟨r,_,hp,hh⟩ := simulate a h hn
  obtain ⟨he,hr⟩ := hh.sound t ht
  exact ⟨r,he,hp he,hr⟩

theorem macro_in (a : NumberOp) (h : Period n z) (hn : 0 < n) (hm : numberMove a n m) :
    0 < m ∧ ∃ y, Run digitMove (macroCode a) z y ∧ Period m y := by
  obtain ⟨r,he,hp,hh⟩ := simulate a h hn
  obtain ⟨hm',rfl⟩ := (he m).mp hm
  obtain ⟨y,hy⟩ := hh.live hm'
  exact ⟨hp hm',y,hy,(hh.sound _ hy).2⟩

theorem macro_safe (a : NumberOp) (h : Period n z) (hn : 0 < n) :
    Safe digitMove Small (macroCode a) z := by
  obtain ⟨r,_,hp,hh⟩ := simulate a h hn
  exact hh.safe fun _ ht => (hh.sound _ ht).2.mono_small (hp (hh.sound _ ht).1)

end Digit
end OpenLoop
end
