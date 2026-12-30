module

public import OpenSwitch.Proofs.Binary

/-!
Read two binary words one column at a time to implement comparison and addition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

theorem Bin.columns (F : ℕ → ℕ → α) (ha : Bin c u) (hb : Bin c v)
    (p : Cost) (hs : ∀ x y, weight (F x y) ≤ p.eval (x.size+y.size))
    (ht : ∀ {κ : Type} {d : κ → Bits} {x y : κ → ℕ} {a b : κ → Bool},
      Bin d x → Bin d y → Works d a → Works d b → Works d (fun z => F (x z) (y z)) →
      Works d (fun z => F (Nat.bit (a z) (x z)) (Nat.bit (b z) (y z)))) :
    Works c fun i => F (u i) (v i) := by
  let n (i : ι) := (u i).size + (v i).size
  let w (i : ι) (j : ℕ) := F (u i >>> (n i-j)) (v i >>> (n i-j))
  have hn : Works c n := ha.size.add hb.size
  suffices hw : Works c fun i => w i (n i) by simpa [w] using hw
  refine Works.iterate w hn ((Works.const (F 0 0)).eq ?_) (hn.bound.eval p) ?_ ?_
  · intro i
    simp [w,n,shift_nil (Nat.le_add_right (u i).size (v i).size),
      shift_nil (Nat.le_add_left (v i).size (u i).size)]
  · intro i j _
    exact (hs _ _).trans (eval_le p (Nat.add_le_add (Nat.size_le_size (shift_le _ _))
      (Nat.size_le_size (shift_le _ _))))
  · intro d hd hj hw
    have hm := hn.along Sigma.fst hd
    have hx := ha.along Sigma.fst hd
    have hy := hb.along Sigma.fst hd
    refine (ht (hx.shift (hm.minus hj)) (hy.shift (hm.minus hj))
      (hx.shift (hm.minus hj.succ)).lo (hy.shift (hm.minus hj.succ)).lo hw).eq fun z => ?_
    rw [shift_step _ _ _ z.2.isLt,shift_step _ _ _ z.2.isLt]

theorem Bin.digits (F : ι → ℕ → α) (ha : Bin c u)
    (h₀ : Works c fun i => F i 0)
    {t : ι → ℕ} (hsize : Small (fun i => (c i).length) t)
    (hs : ∀ i x, x ≤ u i → weight (F i x) ≤ t i)
    (ht : ∀ {κ : Type} {d : κ → Bits} (r : κ → ι) {x : κ → ℕ} {a : κ → Bool},
      Fast d (fun z => c (r z)) → Bin d x → Works d a → Works d (fun z => F (r z) (x z)) →
      Works d (fun z => F (r z) (Nat.bit (a z) (x z)))) :
    Works c fun i => F i (u i) := by
  let n (i : ι) := (u i).size
  let w (i : ι) (j : ℕ) := F i (u i >>> (n i-j))
  have hn : Works c n := ha.size
  suffices hw : Works c fun i => w i (n i) by simpa [w] using hw
  refine Works.iterate w hn (h₀.eq ?_) hsize (fun _ _ _ => hs _ _ (shift_le ..)) ?_
  · intro i
    simp [w,n,shift_nil le_rfl]
  · intro d hd hj hw
    have hm := hn.along Sigma.fst hd
    have hx := ha.along Sigma.fst hd
    refine (ht Sigma.fst hd (hx.shift (hm.minus hj)) (hx.shift (hm.minus hj.succ)).lo hw).eq
      fun z => ?_
    rw [shift_step _ _ _ z.2.isLt]

namespace Bin

theorem lt (ha : Bin c u) (hb : Bin c v) : Tests c fun i => u i < v i := by
  have hh : Works c fun i => decide (u i < v i) := by
    refine columns (fun x y => decide (x < y)) ha hb 1 (by simp) ?_
    intro κ d x y a b hx hy hat hbt h
    have hxlt := h.ofTrue (P := fun i => x i < y i) fun _ => decide_eq_true_iff.symm
    refine (hxlt.or ((hx.same hy).and (hat.truth.not.and hbt.truth))).dec.eq fun i => ?_
    simp only [decide_eq_decide]
    cases a i <;> cases b i <;> simp [Nat.bit] <;> omega
  exact hh.ofTrue fun _ => decide_eq_true_iff.symm

theorem le (ha : Bin c u) (hb : Bin c v) : Tests c fun i => u i ≤ v i :=
  (hb.lt ha).not.iff fun _ => not_lt

theorem twice (ha : Bin c u) : Bin c fun i => 2 * u i := ha.bit (Works.const false)
theorem odd (ha : Bin c u) : Bin c fun i => 2 * u i + 1 := ha.bit (Works.const true)

open Polynomial in
theorem add (ha : Bin c u) (hb : Bin c v) : Bin c fun i => u i + v i := by
  have hh := columns (fun x y => (Digit.mk (x+y), Digit.mk (x+y+1))) ha hb
    (C 3*X+C 6)
  suffices hv : Works c (fun i => (Digit.mk (u i+v i), Digit.mk (u i+v i+1))) from hv.fst.digit
  apply hh
  · intro x y
    simp only [wt_pair,wt_digit,eval_add,eval_mul,eval_C,eval_X]
    have h1 := size_add x y
    have h2 := size_add (x+y) 1
    rw [Nat.size_one] at h2
    omega
  · intro κ d x y a b _ _ hat hbt h
    have hl : Bin d fun i => x i+y i := h.fst.digit
    have hr : Bin d fun i => x i+y i+1 := h.snd.digit
    refine ((hat.cond (hbt.cond hr.twice.store hl.odd.store) (hl.bit hbt).store).pair
      (hat.cond (hr.bit hbt).store (hbt.cond hr.twice.store hl.odd.store))).eq fun i => ?_
    cases a i <;> cases b i <;> simp [Nat.bit] <;> omega

end Bin

end OpenLoop.Timed
end
