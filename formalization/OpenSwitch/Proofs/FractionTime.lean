module

public import OpenSwitch.Proofs.IntegerTime

/-!
Rational arithmetic, order tests and canonical encoding with explicit binary computation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

variable {x y : ι → ℤ} {q r : ι → ℚ}

def fraction (x : ℚ) : ℤ × Digit := (x.num,⟨x.den⟩)
instance : Glyph ℚ := ⟨fun z => write (fraction z)⟩
@[simp] theorem wt_rat (x : ℚ) : weight x = 2*(3+x.num.natAbs.size)+1+x.den.size := by
  change weight (fraction x) = _
  simp [fraction]

namespace Works
theorem num (h : Works c q) : Works c fun i => (q i).num :=
  Works.fst (l := fun i => fraction (q i)) h
theorem den (h : Works c q) : Bin c fun i => (q i).den :=
  (Works.snd (l := fun i => fraction (q i)) h).digit
theorem rat (ha : Works c fun i => (q i).num) (hb : Bin c fun i => (q i).den) : Works c q :=
  ha.pair hb.store

theorem integerRat (h : Works c x) : Works c fun i => (x i : ℚ) :=
  rat (h.eq fun _ => (Rat.num_intCast _).symm) ((Bin.const 1).eq fun _ => (Rat.den_intCast _).symm)

theorem natRat (h : Bin c u) : Works c fun i => (u i : ℚ) :=
  (natInt h).integerRat.eq fun _ => by simp

theorem mkFraction (h : Works c x) (l : Bin c u) : Works c fun i => mkRat (x i) (u i) := by
  refine l.isZero.branch ((const (0:ℚ)).eq fun i => by simp [i.2]) ?_
  have hv := l.sub (Subtype.val (p := fun i => ¬u i = 0))
  have hw := h.sub (Subtype.val (p := fun i => ¬u i = 0))
  have hg := hw.mag.gcd hv
  refine rat ((hw.exactDiv hg (fun _ => Nat.gcd_dvd_left ..)
    (fun i => Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero i.2))).eq ?_)
    ((hv.div hg).eq ?_)
  · intro i
    simp only [Rat.mkRat_def,dite_eq_right i.2,Rat.num_normalize]
  · intro i
    simp only [Rat.mkRat_def,dite_eq_right i.2,Rat.den_normalize]

theorem ratCode (h : Works c q) : Works c fun i => OpenLoop.ratCode (q i) :=
  h.num.intCode.append h.den.bits.frame

theorem readFraction {l : ι → Bits} (h : Works c l) :
    Works c fun i => readRat (l i) :=
  (h.readInteger.fst.mkFraction h.readInteger.snd.readBin).pair h.readInteger.snd.afterFrame

theorem qneg (h : Works c q) : Works c fun i => -q i :=
  rat (h.num.zneg.eq fun _ => (Rat.neg_num _).symm) (h.den.eq fun _ => (Rat.neg_den _).symm)
theorem qadd (h : Works c q) (k : Works c r) : Works c fun i => q i + r i :=
  (((h.num.zmul (natInt k.den)).zadd (k.num.zmul (natInt h.den))).mkFraction
    (h.den.mul k.den)).eq fun _ => by rw [Rat.add_def,Rat.normalize_eq_mkRat]
theorem qsub (h : Works c q) (k : Works c r) : Works c fun i => q i - r i :=
  (h.qadd k.qneg).eq fun _ => (sub_eq_add_neg ..).symm
theorem qmul (h : Works c q) (k : Works c r) : Works c fun i => q i * r i :=
  ((h.num.zmul k.num).mkFraction (h.den.mul k.den)).eq fun _ =>
    by rw [Rat.mul_def,Rat.normalize_eq_mkRat]
theorem qpow (h : Works c q) (n : ℕ) : Works c fun i => (q i)^n := by
  induction n with
  | zero => simp; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.qmul h
theorem zsign (h : Works c x) : Works c fun i => (x i).sign := by
  refine (h.sign.ite (const (-1 : ℤ)) (h.mag.isZero.ite (const 0) (const 1))).eq ?_
  intro i
  split_ifs with hn hz
  · exact (Int.sign_eq_neg_one_of_neg hn).symm
  · simp [Int.natAbs_eq_zero.mp hz]
  · exact (Int.sign_eq_one_of_pos (by omega)).symm
theorem qinv (h : Works c q) : Works c fun i => (q i)⁻¹ :=
  rat ((h.num.zsign.zmul (natInt h.den)).eq fun _ => (Rat.num_inv _).symm)
    ((Bin.ite (h.num.zeq (const 0)) (Bin.const 1) h.num.mag).eq fun _ => (Rat.den_inv _).symm)
theorem qdiv (h : Works c q) (k : Works c r) : Works c fun i => q i / r i :=
  (h.qmul k.qinv).eq fun _ => (div_eq_mul_inv ..).symm
theorem qlt (h : Works c q) (k : Works c r) : Tests c fun i => q i < r i :=
  ((h.num.zmul (natInt k.den)).zlt (k.num.zmul (natInt h.den))).iff fun _ => (Rat.lt_iff ..).symm
theorem qle (h : Works c q) (k : Works c r) : Tests c fun i => q i ≤ r i :=
  (k.qlt h).not.iff fun _ => not_lt
theorem qeq (h : Works c q) (k : Works c r) : Tests c fun i => q i = r i :=
  ((k.qle h).and (h.qle k)).iff fun _ => by constructor <;> intro he <;> exact
    (by first | exact le_antisymm he.2 he.1 | simp [he])
end Works

end OpenLoop.Timed
end
