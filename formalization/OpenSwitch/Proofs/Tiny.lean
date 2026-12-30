module

public import OpenSwitch.Proofs.TowerCost

/-!
Bound accumulated errors in an approximate chain of squarings and control its smallest entries.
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


def tiny (k : ℕ) : ℝ := (tower k : ℝ)⁻¹
@[simp] theorem tiny_zero : tiny 0 = 1/2 := by norm_num [tiny,tower]
theorem tiny_succ (k : ℕ) : tiny (k+1) = tiny k ^ 2 := by
  simp only [tiny,tower,pow_succ (2:ℕ) k,← pow_mul,← inv_pow,Nat.cast_pow]
theorem tiny_pos (k : ℕ) : 0 < tiny k := by unfold tiny tower; positivity
theorem tiny_le (k : ℕ) : tiny k ≤ 1/2 := by
  induction k with
  | zero => rw [tiny_zero]
  | succ k ih =>
    rw [tiny_succ]
    nlinarith [tiny_pos k]
theorem tiny_dec : Antitone tiny := by
  refine antitone_nat_of_succ_le fun i => ?_
  rw [tiny_succ]
  nlinarith [tiny_pos i,tiny_le i]
theorem tiny_quarter {k : ℕ} (h : k ≠ 0) : tiny k ≤ 1/4 := by
  have he := tiny_dec (show 1 ≤ k by omega)
  rw [tiny_succ 0,tiny_zero] at he
  linarith

def defect (y : ℕ → ℝ) (l : ℕ) :=
  (2*y 0-1)^2 + ∑ i ∈ Finset.range l, (y (i+1)-y i^2)^2

theorem defect_nn (y : ℕ → ℝ) (l : ℕ) : 0 ≤ defect y l := by
  unfold defect
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
@[simp] theorem defect_tiny (l : ℕ) : defect tiny l = 0 := by
  norm_num [defect,tiny_succ]

variable {y : ℕ → ℝ} {l : ℕ} {r : ℝ}

theorem control {a : ℝ} (h : a ^ 2 ≤ defect y l)
    (he : 10000 * defect y l < r^2) (hr : 0 < r) : |a| < r/100 := by
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs]
  linarith

theorem tracking (h : 10000 * defect y l < r^2) (hr : 0 < r) (hs : r ≤ 1)
    (i : ℕ) (hi : i ≤ l) : |y i - tiny i| ≤ r / 10 := by
  have h0 : |y 0 - tiny 0| ≤ r / 100 := by
    have e : (2*y 0-1)^2 ≤ defect y l := le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have := abs_lt.mp (control e h hr)
    rw [tiny_zero,abs_le]; constructor <;> linarith
  induction i with
  | zero => linarith
  | succ i ih =>
    specialize ih (by omega)
    have he : (y (i+1)-y i^2)^2 ≤ defect y l := by
      refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
      exact Finset.single_le_sum (f:=fun i => (y (i+1)-y i^2)^2)
        (fun i _ => sq_nonneg _) (Finset.mem_range.mpr hi)
    have ht := control he h hr
    rw [tiny_succ,← sub_add_sub_cancel (y (i+1)) (y i ^ 2) (tiny i ^ 2),sq_sub_sq]
    apply le_trans (abs_add_le ..)
    rw [abs_mul]
    by_cases hz : i = 0
    · subst i
      have hg : |y 0 + tiny 0| ≤ 2 := by
        have := abs_le.mp h0
        rw [tiny_zero] at this ⊢
        rw [abs_le]; constructor <;> linarith
      nlinarith [mul_le_mul hg h0 (abs_nonneg _) (by norm_num)]
    · have hg : |y i + tiny i| ≤ 3/5 := by
        have := abs_le.mp ih
        have := tiny_quarter hz
        rw [abs_le]; constructor <;> linarith [tiny_pos i]
      nlinarith [mul_le_mul hg ih (abs_nonneg _) (by norm_num)]


@[simp] theorem cancel_tiny (k : ℕ) : (tower k:ℝ) * tiny k = 1 :=
  mul_inv_cancel₀ (by unfold tower; positivity)

theorem scaled_bounds {k : ℕ} (hk : k ≤ l) (h : 10000 * defect y l < y l^2)
    (hs : |y l| ≤ 1) (hp : 0 < |y l|) :
    (tower l:ℝ)^2 * y l^2 ≤ 4 ∧ 1 ≤ 4 * (tower k:ℝ)^2 * y k^2 := by
  rw [← sq_abs] at h
  have ht := tracking h hp hs
  have hl : |y l| ≤ 2*tiny l := by
    have he := ht l le_rfl
    have hg := abs_sub_abs_le_abs_sub (y l) (tiny l)
    rw [abs_of_pos (tiny_pos l)] at hg
    linarith
  have hu : tiny k ≤ 2*y k := by
    have he := (abs_le.mp (ht k hk)).1
    linarith [tiny_dec hk,tiny_pos k]
  constructor
  · have he := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (tower l))
    have hj : (tower l:ℝ) * |y l| ≤ 2 := by linarith [cancel_tiny l]
    have hh := pow_le_pow_left₀ (by positivity) hj 2
    rw [mul_pow,sq_abs] at hh
    linarith
  · have he := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (tower k))
    have hj : 1 ≤ (tower k:ℝ) * (2*y k) := by linarith [cancel_tiny k]
    nlinarith [one_le_pow₀ hj (n:=2)]

end StrictReal
end OpenLoop
end
