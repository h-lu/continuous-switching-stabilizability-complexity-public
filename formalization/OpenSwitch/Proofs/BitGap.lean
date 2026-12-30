module

public import OpenSwitch.Proofs.RealSize

/-!
Convert the size of the rational coefficients into a dyadic resolution separating distinct real
roots.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


variable {k b : ℕ} {c : ℕ → ℝ} {t : ℝ}

theorem residual_bound (hk : k ≤ b) (ht : |t| ≤ 1) :
    |residual b k c t - c k| ≤ (2:ℝ)^b * (2^totalBits b c * |t|) := by
  have hh : (↑(Finset.range (b+1)).card:ℝ) ≤ 2^b := by
    rw [Finset.card_range]
    exact_mod_cast (Nat.lt_two_pow_self (n:=b))
  calc
    _ ≤ (↑(Finset.range (b+1)).card:ℝ) * (2^totalBits b c * |t|) := by
      conv_lhs => rhs; rw [← residual_zero hk c]
      rw [residual,residual,← Finset.sum_sub_distrib,← nsmul_eq_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_card_nsmul _ _ _ ?_)
      intro j hj
      by_cases e : k < j
      · simp only [e.le,ite_true,zero_pow (by omega : j-k ≠ 0),mul_zero,sub_zero,abs_mul,abs_pow]
        have hu := (realSize_bound (c j)).1.trans (pow_le_pow_right₀ (by norm_num)
          (bits_le_total c (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
        exact mul_le_mul hu (pow_le_of_le_one (abs_nonneg _) ht (by omega))
          (by positivity) (by positivity)
      · by_cases he : k = j
        · subst j; simp
        · simp only [show ¬ k ≤ j by omega,ite_false,sub_zero,abs_zero]; positivity
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

theorem mesh_bounds (w b : ℕ) : 3*(mesh (w+w+b+2):ℝ) ≤ 1 ∧
    (2:ℝ)^b * (2^w * (3*(mesh (w+w+b+2):ℝ))) < (2^w : ℝ)⁻¹ := by
  rw [mesh_real,pow_add,pow_add,pow_add]
  have hw : (1:ℝ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
  have hb : (1:ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  constructor
  · rw [mul_inv_le_iff₀ (by positivity),one_mul]
    have he : (1:ℝ) ≤ 2 ^ w * 2 ^ w * 2 ^ b := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hw hw) hb
    linarith
  · field_simp
    norm_num

theorem residual_ne (hk : k ≤ b) (he : c k ≠ 0) (ht : |t| < 3*(mesh (depth b c):ℝ)) :
    residual b k c t ≠ 0 := by
  intro e
  obtain ⟨hu,hv⟩ := mesh_bounds (totalBits b c) b
  have h := residual_bound (c:=c) hk (ht.le.trans hu)
  rw [e,zero_sub,abs_neg] at h
  have hc := (realSize_bound (c k)).2 he
  have hd : (2^totalBits b c : ℝ)⁻¹ ≤ |c k| :=
    (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (bits_le_total c hk))).trans hc
  exact hv.not_ge (hd.trans (h.trans (by gcongr; exact ht.le)))

def resolution (b a : ℕ) (f : ℝ → ℝ) :=
  depth (distBound b) (takeCoeff (distBound b) (distanceTest a f))

theorem Good.resolved {a : ℕ} {F : Vec (n+1) → ℝ} (h : Good b a k F)
    (y : Vec n) (hy : project b a k F y ≠ 0) :
    Separated (fiber F y) (3*(mesh (resolution b a (fiber F y)):ℝ)) :=
  h.separate _ _ fun _ ht => residual_ne h.coeff hy ht

end Decision
end OpenLoop
end
