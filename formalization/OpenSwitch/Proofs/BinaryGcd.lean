module

public import OpenSwitch.Proofs.ArithmeticBits

/-!
The Euclidean algorithm on binary data. Two successive remainder steps suffice for a halving
bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

def reducePair (x y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x,y)
  | j+1 =>
    let p := reducePair x y j
    if p.1 = 0 then p else (p.2 % p.1, p.1)

theorem reduce_spec (x y j : ℕ) :
    let p := reducePair x y j
    p.1.gcd p.2 = x.gcd y ∧ p.1 ≤ x ∧ p.2 ≤ x+y := by
  induction j with
  | zero => simp [reducePair]
  | succ j ih =>
    simp only [reducePair]
    split
    · exact ih
    · exact ⟨(Nat.gcd_rec ..).symm.trans ih.1,
        (Nat.mod_lt _ (by omega)).le.trans ih.2.1,by have := ih.2.1; omega⟩

theorem reduce_half (x y j : ℕ) :
    (reducePair x y (j+2)).1 ≤ (reducePair x y j).1 / 2 := by
  simp only [reducePair]
  obtain ⟨v,w,he⟩ : ∃ v w, reducePair x y j = (v,w) := ⟨_,_,rfl⟩
  simp only [he]
  by_cases hv : v = 0
  · simp [hv]
  rw [ite_eq_right hv]
  simp only
  split
  · omega
  · next h =>
    have hl := Nat.mod_lt w (show 0 < v by omega)
    by_cases he : w % v ≤ v/2
    · exact (Nat.mod_lt v (show 0 < w%v by omega)).le.trans he
    rw [Nat.mod_eq_sub_mod hl.le,Nat.mod_eq_of_lt (by omega)]
    omega

theorem reduce_end (x y : ℕ) : (reducePair x y (2*x.size)).2 = x.gcd y := by
  have hl (n : ℕ) : (reducePair x y (2*n)).1 ≤ x >>> n := by
    induction n with
    | zero => simp [reducePair]
    | succ n ih =>
      rw [Nat.mul_succ,Nat.shiftRight_succ]
      exact (reduce_half ..).trans (Nat.div_le_div_right ih)
  have he := hl x.size
  rw [shift_nil le_rfl,Nat.le_zero] at he
  simpa only [he,Nat.gcd_zero_left] using (reduce_spec x y (2*x.size)).1

theorem Bin.gcd (h : Bin c u) (k : Bin c v) : Bin c fun i => Nat.gcd (u i) (v i) := by
  let p (i : ι) (j : ℕ) := reducePair (u i) (v i) j
  let w (i : ι) (j : ℕ) := (Digit.mk (p i j).1,Digit.mk (p i j).2)
  suffices hw : Works c fun i => w i (2*(u i).size) from
    hw.snd.digit.eq fun _ => reduce_end .. 
  refine Works.iterate w ((Works.const 2).mul h.size) (h.store.pair k.store)
    ((((Small.const 3).mul h.bound).add k.bound).add (Small.const 2)) ?_ ?_
  · intro i j _
    simp only [w,p,wt_pair,wt_digit]
    obtain ⟨_,h₁,h₂⟩ := reduce_spec (u i) (v i) j
    have ha := Nat.size_le_size h₁
    have hb := (Nat.size_le_size h₂).trans (size_add ..)
    omega
  · intro d _ _ ha
    refine (ha.fst.digit.isZero.ite ha
      ((ha.snd.digit.mod ha.fst.digit).store.pair ha.fst)).eq ?_
    intro z
    simp only [w,p,reducePair]
    split <;> rfl

end OpenLoop.Timed
end
