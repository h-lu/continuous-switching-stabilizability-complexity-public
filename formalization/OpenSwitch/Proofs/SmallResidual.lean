module

public import OpenSwitch.Proofs.PolyBounds
/-! Quantitative consequences of the strict residual inequality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Rounding

variable {q ν : ℕ} {F : Poly q} {x y : Vec q}

theorem size_one (hx : ∀ i, 0 ≤ x i) : 1 ≤ size x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hx i)

theorem weight_one (ν : ℕ) (F : Poly q) : 1 ≤ weight ν F := by
  unfold weight height
  exact le_add_of_nonneg_right (by positivity)

theorem eps_bound (hx : ∀ i, 0 ≤ x i) :
    0 < epsilon ν F x ∧ epsilon ν F x ≤ 1/100 := by
  have h : 100 ≤ 100 * weight ν F * size x^(ν+1) :=
    (le_mul_of_one_le_right (by norm_num) (weight_one ν F)).trans
      (le_mul_of_one_le_right (by linarith [weight_one ν F]) (one_le_pow₀ (size_one hx)))
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 100) h
  exact ⟨inv_pos.mpr hp,by rw [epsilon,← one_div]; exact one_div_le_one_div_of_le (by norm_num) h⟩

theorem eval_small (hF : ∀ α ∈ F.support, (∑ i, α i) = ν)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hd : ∀ i, |x i-y i| ≤ 2*epsilon ν F x)
    (he : |evalZ F x| < epsilon ν F x) : |evalZ F y| < 1 := by
  have hs := size_one hx
  have hl := weight_one ν F
  have hb : 0 < size x := by linarith
  have hw : 0 < weight ν F := by linarith
  obtain ⟨hp,hq⟩ := eps_bound (ν := ν) (F := F) hx
  have h (i) : Close (2*size x) (2*epsilon ν F x) 1 (x i) (y i) := by
    have hi : x i ≤ size x := by
      have hi := Finset.single_le_sum (f := x) (fun i _ => hx i) (Finset.mem_univ i)
      unfold size
      linarith
    constructor
    · rw [pow_one,abs_of_nonneg (hx i)]; linarith
    · rw [pow_one,abs_of_nonneg (hy i)]; linarith [(abs_le.mp (hd i)).1]
    · rw [pow_one,Nat.cast_one,mul_one]
      exact (hd i).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hb' : height F * (2 * epsilon ν F x * ν * (2*size x)^ν) ≤ 2/100 := by
    have h₁ : (ν:ℝ)*2^ν*height F ≤ weight ν F * size x :=
      le_trans (by unfold weight; linarith) (le_mul_of_one_le_right hw.le hs)
    have h₂ : 2 * epsilon ν F x * size x^ν * (weight ν F * size x) = 2/100 := by
      rw [epsilon,pow_succ]
      field_simp
    rw [← h₂,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ epsilon ν F x * size x^ν by positivity)]
  have hdiff := (diff_eval hF h).trans hb'
  have htri := abs_sub_le (evalZ F y) (evalZ F x) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at htri
  linarith

theorem nearest {t ε : ℝ} (ht : 0 ≤ t) (hs : |Real.sin t| < ε) :
    ∃ k : ℕ, |t - Real.pi*k| ≤ Real.pi/2 ∧ |t - Real.pi*k| ≤ 2*ε := by
  let k := ⌊t/Real.pi+1/2⌋₊
  have h₁ : (k:ℝ) ≤ t/Real.pi + 1/2 := Nat.floor_le (by positivity)
  have h₂ : t/Real.pi + 1/2 < k+1 := Nat.lt_floor_add_one _
  have h₃ := (le_div_iff₀ Real.pi_pos).mp (show (k:ℝ)-1/2 ≤ t/Real.pi by linarith)
  have h₄ := (div_lt_iff₀ Real.pi_pos).mp (show t/Real.pi < k+1/2 by linarith)
  have h : |t-Real.pi*k| ≤ Real.pi/2 := by rw [abs_le]; constructor <;> linarith
  refine ⟨k,h,?_⟩
  have hh := Real.mul_le_sin (abs_nonneg _) h
  rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos]),mul_comm Real.pi,
    Real.sin_sub_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hh
  rw [mul_comm Real.pi]
  rw [div_mul_eq_mul_div] at hh
  have hε := (abs_nonneg _).trans_lt hs
  linarith only [(div_lt_iff₀ Real.pi_pos).mp (hh.trans_lt hs),
    mul_lt_mul_of_pos_left Real.pi_lt_four hε]

def remainder (F : Poly (q+1)) (x y : Vec (q+1)) :=
  ((∑ i, Real.sin (x i)^2) + ((x 0 - 3)*(4 - x 0) - y 0)^2 + evalZ F x ^ 2 +
      ∑ i : Fin q, (x i.succ - 1 - y i.succ)^2)

theorem parts {F : Poly (q+1)} {x y : Vec (q+1)} (hx : ∀ i, 0 ≤ x i)
    (h : residual ν F x y < 1) :
    (∀ i, |Real.sin (x i)| < epsilon ν F x) ∧
    |(x 0 - 3)*(4 - x 0) - y 0| < epsilon ν F x ∧ |evalZ F x| < epsilon ν F x ∧
    ∀ i : Fin q, |x i.succ - 1 - y i.succ| < epsilon ν F x := by
  let a := 100 * weight ν F * size x^(ν+1)
  have ha : 0 < a := inv_pos.mp (eps_bound (F := F) (ν := ν) hx).1
  change a^2 * remainder F x y < 1 at h
  have hs (z : ℝ) (hz : z^2 ≤ remainder F x y) : |z| < epsilon ν F x := by
    have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz (sq_nonneg a)) h
    change |z| < a⁻¹
    rw [← one_div,lt_div_iff₀ ha,← sq_lt_sq₀ (by positivity) zero_le_one,mul_pow,sq_abs,one_pow,mul_comm]
    exact hh
  have hs₁ : 0 ≤ ∑ i, Real.sin (x i)^2 := by positivity
  have hs₂ : 0 ≤ ∑ i : Fin q, (x i.succ - 1 - y i.succ)^2 := by positivity
  have h₀ := sq_nonneg ((x 0 - 3)*(4 - x 0) - y 0)
  have he := sq_nonneg (evalZ F x)
  refine ⟨fun i => hs _ ?_,hs _ ?_,hs _ ?_,fun i => hs _ ?_⟩ <;> unfold remainder
  · linarith [Finset.single_le_sum (f := fun j => Real.sin (x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)]
  · linarith
  · linarith
  · linarith [Finset.single_le_sum (f := fun j : Fin q => (x j.succ - 1 - y j.succ)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)]

end Rounding
end OpenLoop
end
