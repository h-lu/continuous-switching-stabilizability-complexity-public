module

public import OpenSwitch.Proofs.CommonDen

/-!
Bound numerator and denominator sizes in finite sums and products of reduced fractions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

variable {x y : ι → ℤ} {q r : ι → ℚ}

theorem ratWeight (q : ℚ) : weight q ≤ 7 + 3*bitHeight q := by
  rw [wt_rat,bitHeight]
  omega

theorem size_add_max (x y k : ℕ) (hx : x.size ≤ k) (hy : y.size ≤ k) :
    (x+y).size ≤ k+1 := by
  rw [Nat.size_le,pow_succ]
  have := Nat.size_le.mp hx
  have := Nat.size_le.mp hy
  omega

theorem heightFraction (x : ℤ) (y : ℕ) (hy : y ≠ 0) :
    bitHeight (mkRat x y) ≤ max x.natAbs.size y.size := by
  have h : (↑(x.natAbs.gcd y) : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  rw [bitHeight,Rat.mkRat_def,dite_eq_right hy,Rat.num_normalize,Rat.den_normalize,
    Int.natAbs_ediv_of_dvd h,Int.natAbs_natCast]
  exact max_le_max (Nat.size_le_size (Nat.div_le_self ..)) (Nat.size_le_size (Nat.div_le_self ..))

theorem height_add (q r : ℚ) : bitHeight (q+r) ≤ bitHeight q + bitHeight r + 1 := by
  rw [Rat.add_def,Rat.normalize_eq_mkRat]
  refine (heightFraction _ _ (Nat.mul_ne_zero q.den_nz r.den_nz)).trans
    (max_le ((Nat.size_le_size (Int.natAbs_add_le ..)).trans ?_) ?_)
  · rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    apply size_add_max
    · exact (size_mul ..).trans (Nat.add_le_add (le_max_left ..) (le_max_right ..))
    · refine (size_mul ..).trans ?_
      rw [add_comm]
      exact Nat.add_le_add (le_max_right ..) (le_max_left ..)
  · exact ((size_mul ..).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..))).trans
      (Nat.le_succ _)

theorem height_mul (q r : ℚ) : bitHeight (q*r) ≤ bitHeight q + bitHeight r := by
  rw [Rat.mul_def,Rat.normalize_eq_mkRat]
  refine (heightFraction _ _ (Nat.mul_ne_zero q.den_nz r.den_nz)).trans (max_le ?_ ?_)
  · rw [Int.natAbs_mul]
    exact (size_mul ..).trans (Nat.add_le_add (le_max_left ..) (le_max_left ..))
  · exact (size_mul ..).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..))

theorem sumHeight (l : List ℚ) : bitHeight l.sum ≤ 1 + weight l := by
  induction l with
  | nil => simp [bitHeight]
  | cons x l ih =>
    rw [List.sum_cons,wt_cons]
    have h := height_add x l.sum
    have hh := wt_height x
    omega

theorem prodHeight (l : List ℚ) : bitHeight l.prod ≤ 1 + weight l := by
  induction l with
  | nil => simp [bitHeight]
  | cons x l ih =>
    rw [List.prod_cons,wt_cons]
    have h := height_mul x l.prod
    have hh := wt_height x
    omega

namespace Works
variable {l : ι → List ℚ}

theorem rationalFold (h : Works c l) (F : List ℚ → ℚ) (g : ℚ → ℚ → ℚ)
    (he : ∀ l x, F (l++[x]) = g (F l) x)
    (hb : ∀ l, bitHeight (F l) ≤ 1+weight l)
    (hg : ∀ {κ : Type} {d : κ → Bits} {x y : κ → ℚ},
      Works d x → Works d y → Works d fun i => g (x i) (y i)) :
    Works c fun i => F (l i) := by
  suffices hw : Works c fun i => F ((l i).take (l i).length) by simpa using hw
  refine iterate (fun i j => F ((l i).take j)) h.length (by simp; exact const _)
    ((Small.const 7).add ((Small.const 3).mul ((Small.const 1).add h.size))) ?_ ?_
  · intro i j _
    exact (ratWeight _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((hb _).trans (Nat.add_le_add_left (wt_take ..) _))) _)
  intro d hd hj ha
  exact (hg ha ((h.along Sigma.fst hd).get hj fun z => z.2.isLt)).eq fun z =>
    by rw [List.take_succ_eq_append_getElem z.2.isLt,he]

theorem qsum (h : Works c l) : Works c fun i => (l i).sum :=
  h.rationalFold List.sum (· + ·) (by simp) sumHeight qadd

theorem qprod (h : Works c l) : Works c fun i => (l i).prod :=
  h.rationalFold List.prod (· * ·) (by simp) prodHeight qmul

theorem qsumFin {F : ∀ i, Fin (u i) → ℚ} (h : Works c u)
    (hk : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Works d (fun z => F z.1 z.2)) : Works c fun i => ∑ j, F i j :=
  (h.ofFn hk).qsum.eq fun _ => List.sum_ofFn ..

theorem qprodFin {F : ∀ i, Fin (u i) → ℚ} (h : Works c u)
    (hk : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Works d (fun z => F z.1 z.2)) : Works c fun i => ∏ j, F i j :=
  (h.ofFn hk).qprod.eq fun _ => List.prod_ofFn ..
end Works

end OpenLoop.Timed
end
