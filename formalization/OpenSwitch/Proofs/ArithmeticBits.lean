module

public import OpenSwitch.Proofs.Columns

/-!
Binary subtraction, multiplication and long division with polynomial bounds on intermediate
data.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

namespace Bin
open Polynomial in
theorem minus (ha : Bin c u) (hb : Bin c v) : Bin c fun i => u i - v i := by
  suffices hv : Works c (fun i => (Digit.mk (u i-v i), Digit.mk (u i-v i-1))) from hv.fst.digit
  refine columns (fun x y => (Digit.mk (x-y),Digit.mk (x-y-1))) ha hb (C 3*X+1) ?_ ?_
  · intro x y
    simp only [wt_pair,wt_digit,eval_add,eval_mul,eval_C,eval_X,eval_one]
    have h1 := Nat.size_le_size (Nat.sub_le x y)
    have h2 := Nat.size_le_size (Nat.sub_le (x-y) 1)
    omega
  · intro κ d x y a b hx hy hat hbt h
    have hl : Bin d fun i => x i-y i := h.fst.digit
    have hr : Bin d fun i => x i-y i-1 := h.snd.digit
    have he := (hx.same hy).and (hat.truth.and hbt.truth.not)
    refine ((hy.lt hx).ite
      ((hat.cond (hbt.cond hl.twice.store hl.odd.store)
        (hbt.cond hr.odd.store hl.twice.store)).pair
        (hat.cond (hbt.cond hr.odd.store hl.twice.store)
          (hbt.cond hr.twice.store hr.odd.store)))
      ((he.ite (const 1).store (const 0).store).pair (const 0).store)).eq fun i => ?_
    cases a i <;> cases b i <;> simp [Nat.bit] <;> split_ifs <;> simp_all only
      [Prod.mk.injEq,Digit.mk.injEq] <;> omega

theorem mul (ha : Bin c u) (hb : Bin c v) : Bin c fun i => u i * v i := by
  refine digits (fun i x => Digit.mk (x*v i)) ha
    (by simp; exact Works.const _) (ha.bound.add hb.bound) ?_ ?_
  · intro i x hx
    rw [wt_digit]
    exact (size_mul _ _).trans (Nat.add_le_add_right (Nat.size_le_size hx) _)
  · intro κ d r x a hd _ hat h
    have hw := h.digit.twice
    refine (hat.cond (hw.add (hb.along r hd)).store hw.store).eq ?_
    intro i; cases a i <;> simp [Nat.bit,add_mul,mul_assoc]

theorem pow (ha : Bin c u) (n : ℕ) : Bin c fun i => (u i)^n := by
  induction n with
  | zero => simpa only [pow_zero] using (const (c := c) 1)
  | succ n ih => simp only [pow_succ]; exact ih.mul ha

theorem divStep (x y : ℕ) (a : Bool) :
    let r := Nat.bit a (x%y)
    let q := x/y
    (if 0 < y ∧ y ≤ r then (Digit.mk (2*q+1),Digit.mk (r-y))
    else (Digit.mk (2*q),Digit.mk r)) =
    (Digit.mk (Nat.bit a x/y),Digit.mk (Nat.bit a x%y)) := by
  intro r q
  by_cases hy : 0 < y
  · have hr : r < 2*y := by
      have h := Nat.mod_lt x hy
      dsimp [r]
      cases a <;> simp [Nat.bit] <;> omega
    have hs : r + y*(2*q) = Nat.bit a x := by
      rw [Nat.bit_val]
      dsimp [r,q]
      rw [Nat.bit_val,show y*(2*(x/y)) = 2*(y*(x/y)) by ring]
      have h := Nat.div_add_mod x y
      omega
    split
    · next h =>
      have he : Nat.bit a x/y = 2*q+1 ∧ Nat.bit a x%y = r-y :=
        (Nat.div_mod_unique hy).mpr ⟨by rw [mul_add,mul_one]; omega, by omega⟩
      rw [he.1,he.2]
    · next h =>
      have he : Nat.bit a x/y = 2*q ∧ Nat.bit a x%y = r :=
        (Nat.div_mod_unique hy).mpr ⟨hs,by omega⟩
      rw [he.1,he.2]
  · simp [r,q,Nat.eq_zero_of_not_pos hy]

theorem divMod (ha : Bin c u) (hb : Bin c v) :
    Works c fun i => (Digit.mk (u i/v i),Digit.mk (u i%v i)) := by
  refine digits (fun i x => (Digit.mk (x/v i),Digit.mk (x%v i))) ha
    (by simp; exact Works.const _) (((Small.const 3).mul ha.bound).add (Small.const 1)) ?_ ?_
  · intro i x hx
    simp only [wt_pair,wt_digit]
    have h1 := Nat.size_le_size ((Nat.div_le_self x (v i)).trans hx)
    have h2 := Nat.size_le_size ((Nat.mod_le x (v i)).trans hx)
    omega
  · intro κ d r x a hd _ hat h
    have hy := hb.along r hd
    have hr := h.snd.digit.bit hat
    have hq := h.fst.digit
    exact ((((const 0).lt hy).and (hy.le hr)).ite
      (hq.odd.store.pair (hr.minus hy).store)
      (hq.twice.store.pair hr.store)).eq fun _ => divStep _ _ _

theorem div (ha : Bin c u) (hb : Bin c v) : Bin c fun i => u i / v i :=
  (ha.divMod hb).fst.digit
theorem mod (ha : Bin c u) (hb : Bin c v) : Bin c fun i => u i % v i :=
  (ha.divMod hb).snd.digit
end Bin

theorem Works.bin (h : Works c u) : Bin c u := by
  refine Bin.iterate (fun _ j => j) h (Bin.const _) h.bound ?_ ?_
  · intro i j hj; exact (size_nat j).trans hj
  · intro d _ _ ha; exact ha.add (Bin.const 1)
theorem Works.natCode (h : Works c u) : Works c fun i => OpenLoop.natCode (u i) :=
  h.bin.bits.frame

end OpenLoop.Timed
end
