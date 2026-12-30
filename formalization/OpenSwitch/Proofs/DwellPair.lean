module

public import OpenSwitch.Proofs.DwellHold
/-! Uniform growth across one short hold, including the case u = v. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Dwell

variable {M : Mat n} {u v h T Δ : ℝ} {i : Fin n} {z : ℝ → Vec n} {y : ℝ → ℝ} {x : Vec (n+1)}

def factor (u h : ℝ) := 16 * Real.exp (2*u) * Real.exp (1 / Real.sqrt h)
def bonus (u v h : ℝ) := (1-h) / (2 * factor u h * limit u v h)
def gain (u v h : ℝ) := bonus u v h / (4 * (1 + bonus u v h))

theorem factor_pos (u h : ℝ) : 0 < factor u h := by unfold factor; positivity

theorem Data.bonus_pos (D : Data M u v h) : 0 < bonus u v h :=
  div_pos (sub_pos.mpr D.lt) (mul_pos (mul_pos (by norm_num) (factor_pos u h)) D.limit_pos)

theorem Data.gain_pos (D : Data M u v h) : 0 < gain u v h := by
  have hb := D.bonus_pos
  unfold gain
  positivity

theorem Hold.scaled (P : Hold M u v i z y T) (D : Data M u v h) (hT : T ≤ 1)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    gap M h (Real.exp (u*r) • z r) ≤
      Real.exp (2*u) * (2 * (Real.exp (1 / Real.sqrt h) * y 0) * slopeH M u v z y r) := by
  rw [gap_scale,← Real.exp_nat_mul]
  have he : (2:ℕ)*(u*r) ≤ 2*u := by
    norm_num
    linarith only [mul_le_of_le_one_right D.up.le (hr.2.trans hT)]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (D.test _ (P.nonneg r hr))).trans
    (mul_le_mul_of_nonneg_left (P.slope_bound D hT hr) (Real.exp_pos _).le)

theorem Hold.gap_pair (P : Hold M u v i z y T) (D : Data M u v h)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ((t-s) * y 0)^2 * (1-h) ≤ 2 * (gap M h (Real.exp (u*s) • z s) +
      gap M h (Real.exp (u*t) • z t)) := by
  obtain ⟨a,ha,he⟩ := P.separation D hs hst ht
  have hq := parallel_gap M h (Real.exp (u*s) • z s) (Real.exp (u*t) • z t)
  rw [he,gap_scale,gap_unit,D.diag] at hq
  have hy := P.ypos 0 ⟨le_rfl,hs.trans (hst.trans ht)⟩
  have hz (j : Fin n) : 0 ≤ (Real.exp (u*s) • z s + Real.exp (u*t) • z t) j :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (P.nonneg s ⟨hs,hst.trans ht⟩ j))
      (mul_nonneg (Real.exp_pos _).le (P.nonneg t ⟨hs.trans hst,ht⟩ j))
  rw [← hq]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hst) hy.le) ha _) (sub_nonneg.mpr D.lt.le)).trans
    (le_add_of_nonneg_left (D.test _ hz))

theorem Hold.pair (P : Hold M u v i z y T) (D : Data M u v h) (ht : 0 ≤ T) (hT : T ≤ 1)
    (r : ℝ) (hr : r ∈ Icc 0 (T/2)) :
    T^2 * y 0 * (1-h) / factor u h ≤ slopeH M u v z y r + slopeH M u v z y (r+T/2) := by
  have hm : r ≤ r+T/2 := le_add_of_nonneg_right (by positivity)
  have he : r+T/2 ≤ T := by linarith [hr.2]
  have hl := (P.gap_pair D hr.1 hm he).trans (mul_le_mul_of_nonneg_left
    (add_le_add (P.scaled D hT ⟨hr.1,hm.trans he⟩)
      (P.scaled D hT ⟨hr.1.trans hm,he⟩)) (by norm_num))
  rw [div_le_iff₀ (factor_pos _ _)]
  apply le_of_mul_le_mul_left _ (P.ypos 0 ⟨le_rfl,ht⟩)
  unfold factor
  linarith only [hl]

theorem Hold.short (P : Hold M u v i z y T) (D : Data M u v h) (ht : 0 ≤ T) (hT : T ≤ 1) :
    (1 + bonus u v h * T^3) * H M u v (z 0) (y 0) ≤ H M u v (z T) (y T) := by
  have h₀ := P.ypos _ ⟨le_rfl,ht⟩
  have hH := D.H_le (P.nonneg 0 ⟨le_rfl,ht⟩) h₀ (P.epos 0 ⟨le_rfl,ht⟩).le
  have hh := (P.line ht D).paired ht (P.pair D ht hT)
  have hf := factor_pos u h
  have hk := D.limit_pos
  rw [add_mul,one_mul,add_comm,← le_sub_iff_add_le]
  refine (mul_le_mul_of_nonneg_left hH (mul_nonneg D.bonus_pos.le (by positivity))).trans
    (le_trans (le_of_eq ?_) hh)
  unfold bonus
  field_simp

theorem bonus_exp {a : ℝ} (ha : 0 < a) (hd : 0 < Δ) (ht : Δ/2 ≤ T) (hT : T ≤ 1) :
    Real.exp (a / (4 * (1+a)) * Δ^2 * T) ≤ 1 + a * T^3 := by
  have ht₀ : 0 < T := by linarith
  have hs : 0 < 1+a*T^3 := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hl
  apply (Real.le_log_iff_exp_le hs).mp
  refine le_trans (b := 1 - (1+a*T^3)⁻¹) ?_ (by linarith)
  have h₁ : Δ^2 ≤ 4*T^2 := by nlinarith [sq_le_sq₀ hd.le (show 0 ≤ 2*T by positivity)]
  have h₂ : 1+a*T^3 ≤ 1+a := by
    have h : T^3 ≤ 1 := pow_le_one₀ ht₀.le hT
    linarith [mul_le_of_le_one_right ha.le h]
  calc
    _ ≤ a / (4 * (1+a)) * (4*T^2) * T := by gcongr
    _ = a*T^3/(1+a) := by field_simp
    _ ≤ a*T^3/(1+a*T^3) := by gcongr
    _ = 1 - (1+a*T^3)⁻¹ := by field_simp; ring

end Dwell
end OpenLoop
end
