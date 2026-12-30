module

public import OpenSwitch.Proofs.Tiny

/-!
Preserve existence of a zero by a strict inequality with penalties for imperfect squaring.

For an exact chain, division by the square of the last entry produces the penalized objective
with the reciprocal of this square as weight. Conversely a negative test forces the last entry
to be nonzero and the chain error to be small. The bounds in Tiny then put the weight and
threshold in the range of the strict lower bound from Quantitative.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace StrictReal
open Timed


def strictCost (P : Form n) (k l : ℕ) (x : Point n) (y : ℕ → ℝ) :=
  10000 * defect y l + y l ^ 4 +
    y k ^ 2 * (6 * val P x + y l ^ 2 * penalty x) - y l ^ 2

variable {P : Form n} {k l : ℕ}

theorem exact_witness (hp : Low 4 P) (hn : Nonneg P)
    (hl : Sufficient n (magnitude P) k l) {a : Point n} (ha : val P a = 0) :
    ∃ x y, strictCost P k l x y < 0 := by
  let b := valueCeil n (magnitude P)
  obtain ⟨x,hx⟩ := small_at_zero hp hn ha (le_refl b) ((tiny l ^ 2)⁻¹)
  have ht : 0 < tiny l ^ 2 := pow_pos (tiny_pos l) _
  have hk : 0 < tiny k ^ 2 := pow_pos (tiny_pos k) _
  have he : (b : ℝ)+1 ≤ (tower k:ℝ)^2 := by exact_mod_cast hl.2.1
  have hu := mul_le_mul_of_nonneg_left he hk.le
  have hc : tiny k ^ 2 * (tower k:ℝ)^2 = 1 := by rw [← mul_pow,mul_comm,cancel_tiny,one_pow]
  have hT := pow_le_pow_left₀ (tiny_pos l).le (tiny_dec hl.1) 2
  have hv : tiny l^2 + tiny k^2 * objective P ((tiny l ^ 2)⁻¹) x < 1 := by
    linarith [mul_lt_mul_of_pos_left hx hk]
  refine ⟨x,tiny,?_⟩
  have eq : (tiny l ^ 2) * objective P ((tiny l ^ 2)⁻¹) x =
      6 * val P x + tiny l ^ 2 * penalty x := by
    unfold objective
    rw [mul_add]
    field_simp [(tiny_pos l).ne']
  rw [strictCost,defect_tiny,← eq]
  linarith only [mul_lt_mul_of_pos_left hv ht]

theorem false_for_positive (hp : Low 4 P) (hn : ∀ x, 0 < val P x)
    (hl : Sufficient n (magnitude P) k l) (x : Point n) (y : ℕ → ℝ) :
    0 ≤ strictCost P k l x y := by
  let r := y l ^ 2
  have hr : 0 ≤ r := sq_nonneg _
  let z := y k ^ 2 * (6 * val P x + r * penalty x)
  have hz : 0 ≤ z := mul_nonneg (sq_nonneg _) (add_nonneg (by have := hn x; positivity)
    (mul_nonneg hr (penalty_nn _)))
  have hd := defect_nn y l
  by_contra! e
  have h : 10000 * defect y l + r^2 + z < r := by
    unfold r z
    unfold strictCost at e
    linarith
  have ht : 0 < r := by nlinarith
  have hs : |y l| ≤ 1 := by
    have hh : |y l|^2 = r := sq_abs _
    have he : r ≤ 1 := by nlinarith
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num) (by rwa [hh,one_pow])
  have ht' : 0 < |y l| := abs_pos.mpr (by intro he; unfold r at ht; simp [he] at ht)
  obtain ⟨h1,h2⟩ := scaled_bounds hl.1 (by change _ < r; nlinarith) hs ht'
  let b := 4*tower k^2
  have hw : (inputCeil n (magnitude P) b : ℝ) ≤ r⁻¹ := by
    have hb : (4:ℝ)*inputCeil n (magnitude P) b ≤ (tower l:ℝ)^2 := by exact_mod_cast hl.2.2
    rw [← one_div,le_div_iff₀ ht]
    change _ * r ≤ _ at h1
    linarith [mul_le_mul_of_nonneg_right hb hr]
  have hb : valueCeil n (magnitude P) ≤ b := by unfold b; have := hl.2.1; omega
  have hg := large_for_positive hp hn hb hw x
  have he : r * objective P r⁻¹ x = 6 * val P x + r * penalty x := by
    unfold objective
    rw [mul_add]
    field_simp
  have hu : 1 ≤ y k ^ 2 * (b:ℝ) := by dsimp [b]; push_cast; linarith
  have huv : r ≤ z := by
    unfold z
    rw [← he]
    have hx := mul_le_mul_of_nonneg_left hg (sq_nonneg (y k))
    linarith only [mul_le_mul_of_nonneg_left (hu.trans hx) hr]
  nlinarith

theorem strict_iff (hp : Low 4 P) (hn : Nonneg P)
    (hl : Sufficient n (magnitude P) k l) :
    (∃ x y, strictCost P k l x y < 0) ↔ ∃ x, val P x = 0 := by
  constructor
  · rintro ⟨x,y,h⟩
    by_contra! he
    exact h.not_ge (false_for_positive hp (fun u => lt_of_le_of_ne (hn u) (Ne.symm (he u))) hl x y)
  · exact fun ⟨_,ha⟩ => exact_witness hp hn hl ha

end StrictReal
end OpenLoop
end
