module

public import OpenSwitch.Proofs.FrameTime

/-!
Signed binary arithmetic, exact division and decoding for the integer part of a rational.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

variable {x y : ι → ℤ} {q r : ι → ℚ}

def signed (x : ℤ) : Bool × Digit := (decide (x < 0),⟨x.natAbs⟩)
instance : Glyph ℤ := ⟨fun z => write (signed z)⟩
@[simp] theorem wt_int (x : ℤ) : weight x = 3+x.natAbs.size := by
  change weight (signed x) = _
  simp [signed]

namespace Works

theorem sign (h : Works c x) : Tests c fun i => x i < 0 :=
  (Works.fst (l := fun i => signed (x i)) h).ofTrue fun _ => decide_eq_true_iff.symm
theorem mag (h : Works c x) : Bin c fun i => (x i).natAbs :=
  (Works.snd (l := fun i => signed (x i)) h).digit
theorem int (hs : Tests c fun i => x i < 0) (hm : Bin c fun i => (x i).natAbs) :
    Works c x := (hs.dec.pair hm.store).fast

theorem intCode (h : Works c x) : Works c fun i => OpenLoop.intCode (x i) :=
  h.sign.dec.singleton.append h.mag.bits.frame

theorem natInt (h : Bin c u) : Works c fun i => (u i : ℤ) :=
  int ((Tests.const False).iff fun i => by simp) (h.eq fun i => by simp)
theorem zneg (h : Works c x) : Works c fun i => -x i :=
  int ((h.sign.or h.mag.isZero).not.iff fun i => by omega) (h.mag.eq fun i => by simp)

theorem zmul (h : Works c x) (k : Works c y) : Works c fun i => x i * y i := by
  have pos {x : ι → ℤ} (hx : Works c x) : Tests c fun i => 0 < x i :=
    hx.zneg.sign.iff fun _ => by omega
  exact int ((((pos h).and k.sign).or (h.sign.and (pos k))).iff fun _ => mul_neg_iff.symm)
    ((h.mag.mul k.mag).eq fun _ => (Int.natAbs_mul ..).symm)

theorem plusPart (h : Works c x) : Bin c fun i => (x i).toNat :=
  (Bin.ite h.sign (Bin.const 0) h.mag).eq fun _ => by split <;> omega

theorem diffNat (h : Bin c u) (k : Bin c v) : Works c fun i => (u i : ℤ) - v i :=
  int ((h.lt k).iff fun _ => by omega)
    (((h.minus k).add (k.minus h)).eq fun _ => by omega)

theorem zadd (h : Works c x) (k : Works c y) : Works c fun i => x i + y i :=
  (diffNat (h.plusPart.add k.plusPart) (h.zneg.plusPart.add k.zneg.plusPart)).eq fun _ => by omega
theorem zsub (h : Works c x) (k : Works c y) : Works c fun i => x i - y i :=
  (h.zadd k.zneg).eq fun _ => (sub_eq_add_neg ..).symm
theorem zlt (h : Works c x) (k : Works c y) : Tests c fun i => x i < y i :=
  (h.zsub k).sign.iff fun _ => sub_neg
theorem zle (h : Works c x) (k : Works c y) : Tests c fun i => x i ≤ y i :=
  (k.zlt h).not.iff fun _ => not_lt
theorem zeq (h : Works c x) (k : Works c y) : Tests c fun i => x i = y i :=
  (h.zsub k).mag.isZero.iff fun _ => by omega

theorem exactDiv (h : Works c x) (hu : Bin c u) (hd : ∀ i, u i ∣ (x i).natAbs) (hp : ∀ i, 0 < u i) :
    Works c fun i => x i / (u i : ℤ) := by
  refine int (h.sign.iff ?_) ((h.mag.div hu).eq ?_)
  · intro i
    exact ⟨fun h => Int.ediv_neg_of_neg_of_pos h (by exact_mod_cast hp i),
      fun e => by_contra fun a => e.not_ge (Int.ediv_nonneg (not_lt.mp a) (by omega))⟩
  · intro i
    rw [Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr (hd i))]
    simp

theorem readInteger {l : ι → Bits} (h : Works c l) :
    Works c fun i => ((readInt (l i)).1,(readInt (l i)).2) := by
  have hv := natInt h.tail.readBin
  refine (((h.headD (const false)).cond hv.zneg hv).pair h.tail.afterFrame).eq ?_
  intro i
  simp only [readInt]
  cases l i with
  | nil => rfl
  | cons a t => cases a <;> rfl

end Works

end OpenLoop.Timed
end
