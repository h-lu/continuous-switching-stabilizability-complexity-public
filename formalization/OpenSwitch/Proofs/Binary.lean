module

public import OpenSwitch.Proofs.BitsTime
public import Mathlib.Data.Nat.Size
public import OpenSwitch.Proofs.Codec

/-!
Binary values with running time measured in bit length. Iteration bounds account for
intermediate sizes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

structure Digit where
  val : ℕ
instance : Glyph Digit := ⟨fun a => a.val.bits⟩
@[simp] theorem wt_digit (x : ℕ) : weight (Digit.mk x) = x.size := Nat.size_eq_bits_len _
def Bin (c : ι → Bits) (u : ι → ℕ) := Fast c (fun i => (u i).bits)

namespace Bin
theorem store (h : Bin c u) : Works c fun i => Digit.mk (u i) := h
theorem bits (h : Bin c u) : Works c fun i => (u i).bits := Fast.unpack h
theorem of_bits (h : Works c fun i => (u i).bits) : Bin c u := h.raw

theorem size (h : Bin c u) : Works c fun i => (u i).size := by
  simpa only [wt_digit] using h.store.wt
theorem bound (h : Bin c u) : Small (fun i => (c i).length) (fun i => (u i).size) := h.size.bound
theorem const (n : ℕ) : Bin c fun _ => n := Fast.const _
theorem eq (h : Bin c u) (e : ∀ i, u i = v i) : Bin c v := funext e ▸ h
theorem sub (h : Bin c u) (r : κ → ι) : Bin (fun k => c (r k)) (fun k => u (r k)) :=
  h.store.sub r
theorem along (h : Bin c u) (r : κ → ι) {d : κ → Bits} (hc : Fast d (fun k => c (r k))) :
    Bin d (fun k => u (r k)) := h.store.along r hc

theorem ite {P : ι → Prop} [∀ i, Decidable (P i)] (hp : Tests c P) (h : Bin c u) (k : Bin c v) :
    Bin c fun i => if P i then u i else v i :=
  (hp.ite h.store k.store).eq (g := fun i => Digit.mk (if P i then u i else v i))
    fun i => by split <;> rfl
theorem branch {P : ι → Prop} (hp : Tests c P)
    (ha : Bin (fun k : {i // P i} => c k) (fun k => u k))
    (hb : Bin (fun k : {i // ¬ P i} => c k) (fun k => u k)) : Bin c u :=
  hp.branch (f := fun i => Digit.mk (u i)) ha.store hb.store

theorem same (h : Bin c u) (l : Bin c v) : Tests c fun i => u i = v i :=
  (h.bits.sameBits l.bits).iff fun _ =>
    (Function.LeftInverse.injective (f := Nat.bits) (g := unbits) unbits_bits).eq_iff

theorem isZero (h : Bin c u) : Tests c fun i => u i = 0 := h.same (const 0)

theorem bit (h : Bin c u) (hb : Works c b) : Bin c fun i => Nat.bit (b i) (u i) := by
  refine of_bits (((h.isZero.and hb.truth.not).ite (Works.const []) (hb.cons h.bits)).eq ?_)
  intro i
  split
  · next e => simp [e.1,Bool.eq_false_iff.mpr e.2]
  · next e => exact (Nat.bits_append_bit _ _ (by tauto)).symm

theorem lo (h : Bin c u) : Works c fun i => (u i).bodd := by
  refine (h.bits.headD (Works.const false)).eq fun i => ?_
  rw [Nat.bodd_eq_bits_head]
  cases (u i).bits <;> rfl

theorem shift (h : Bin c u) (j : Works c v) : Bin c fun i => u i >>> v i := by
  refine of_bits ((h.bits.drop j).eq fun i => ?_)
  generalize v i = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.shiftRight_succ,← Nat.div2_val,Nat.div2_bits_eq_tail,← ih,List.tail_drop]

theorem iterate {n : ι → ℕ} (a : ι → ℕ → ℕ) (hn : Works c n) (h₀ : Bin c fun i => a i 0)
    {t : ι → ℕ} (hsize : Small (fun i => (c i).length) t)
    (hs : ∀ i j, j ≤ n i → (a i j).size ≤ t i)
    (ht : ∀ (d : Stage n → Bits), Fast d (fun z => c z.1) →
      Works d (fun z => z.2.val) → Bin d (fun z => a z.1 z.2.val) →
      Bin d (fun z => a z.1 (z.2.val+1))) :
    Bin c fun i => a i (n i) :=
  Works.iterate (fun i j => Digit.mk (a i j)) hn h₀.store hsize
    (by simpa only [wt_digit]) (fun d hd hj ha => (ht d hd hj ha).store)

end Bin

theorem Works.digit {a : ι → Digit} (h : Works c a) : Bin c fun i => (a i).val := h

theorem size_add (a b : ℕ) : (a+b).size ≤ a.size+b.size+1 := by
  have ha := Nat.size_le.mp (Nat.le_add_right a.size b.size)
  have hb := Nat.size_le.mp (Nat.le_add_left b.size a.size)
  rw [Nat.size_le,pow_succ]
  omega

theorem size_mul (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem size_nat (a : ℕ) : a.size ≤ a :=
  Nat.size_le.mpr (Nat.lt_two_pow_self)
theorem size_bit (a : ℕ) (b : Bool) : (Nat.bit b a).size ≤ a.size+1 := by
  by_cases h : Nat.bit b a = 0
  · simp [h]
  · rw [Nat.size_bit h]

theorem shift_le (a k : ℕ) : a >>> k ≤ a := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..
theorem shift_nil {a n : ℕ} (h : a.size ≤ n) : a >>> n = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.size_le.mp h)
theorem shift_step (a n j : ℕ) (hj : j < n) :
    Nat.bit (a >>> (n-(j+1))).bodd (a >>> (n-j)) = a >>> (n-(j+1)) := by
  conv_lhs => arg 2; rw [show n-j = n-(j+1)+1 by omega,Nat.shiftRight_succ]
  exact Nat.bit_bodd_div2 _

end OpenLoop.Timed
end
