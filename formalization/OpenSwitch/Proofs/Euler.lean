module

public import OpenSwitch.Proofs.Certificates
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rational enclosure of an exponential product

Arithmetic in the verifier is rational. The estimates use the same Euclidean
operator norm as the frozen test. Summing entry magnitudes gives a rational
upper bound which tends to zero on powers of every strict contraction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

@[simp] theorem realMat_one : realMat (1 : RatMat d) = 1 :=
  map_one (Rat.castHom ℝ).mapMatrix

@[simp] theorem realMat_zero : realMat (0 : RatMat d) = 0 :=
  map_zero (Rat.castHom ℝ).mapMatrix

@[simp] theorem realMat_add (A B : RatMat d) : realMat (A+B) = realMat A + realMat B :=
  map_add (Rat.castHom ℝ).mapMatrix A B

@[simp] theorem realMat_sub (A B : RatMat d) : realMat (A-B) = realMat A - realMat B :=
  map_sub (Rat.castHom ℝ).mapMatrix A B

@[simp] theorem realMat_mul (A B : RatMat d) : realMat (A*B) = realMat A * realMat B :=
  map_mul (Rat.castHom ℝ).mapMatrix A B

@[simp] theorem realMat_pow (A : RatMat d) (n : ℕ) : realMat (A^n) = realMat A ^ n :=
  map_pow (Rat.castHom ℝ).mapMatrix A n

@[simp] theorem realMat_smul (a : ℚ) (A : RatMat d) :
    realMat (a • A) = (a:ℝ) • realMat A := by ext; simp [realMat]

theorem abs_le_length (x : Vec d) (i : Fin d) : |x i| ≤ length₂ x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (x j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem length_le_sum (x : Vec d) : length₂ x ≤ ∑ i, |x i| := by
  rw [length₂,Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _), by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => |x i|) (fun _ _ => abs_nonneg _)⟩

namespace Search

def mass (A : Mat d) : ℝ := ∑ i, ∑ j, |A i j|
def sizeQ (A : RatMat d) : ℚ := ∑ i, ∑ j, |A i j|

@[simp] theorem mass_zero : mass (0 : Mat d) = 0 := by simp [mass]

theorem continuous_mass : Continuous (mass : Mat d → ℝ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).abs

theorem norm_le_mass (A : Mat d) : ‖A‖ ≤ mass A := by
  apply opNorm_le_of_length (by unfold mass; positivity)
  intro x
  refine (length_le_sum _).trans ?_
  rw [mass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul,Matrix.mulVec,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_length x j) (abs_nonneg _)

@[simp] theorem cast_sizeQ (A : RatMat d) : (sizeQ A : ℝ) = mass (realMat A) := by
  simp [mass,sizeQ,realMat]

structure Estimate (X Y : Mat d) (S δ : ℝ) : Prop where
  bound : ‖X‖ ≤ S
  approx : ‖Y‖ ≤ S
  error : ‖X-Y‖ ≤ δ*S

variable {X Y U V : Mat d} {S T δ ε : ℝ}

theorem Estimate.mul (h : Estimate X Y S δ) (h' : Estimate U V T ε) :
    Estimate (X*U) (Y*V) (S*T) (δ+ε) := by
  have hS := (norm_nonneg _).trans h.bound
  exact ⟨(norm_mul_le _ _).trans (mul_le_mul h.bound h'.bound (norm_nonneg _) hS),
    (norm_mul_le _ _).trans (mul_le_mul h.approx h'.approx (norm_nonneg _) hS),
    (product_error h.error h'.bound h.approx h'.error).trans_eq (by ring)⟩

variable [NeZero d]

theorem Estimate.one : Estimate (1 : Mat d) 1 1 0 := by constructor <;> simp

theorem Estimate.pow (h : Estimate X Y S δ) (n : ℕ) :
    Estimate (X^n) (Y^n) (S^n) (n*δ) := by
  induction n with
  | zero => simpa using (Estimate.one (d := d))
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem unit_step {K : ℝ} (hX : ‖X‖ ≤ K) (hY : ‖Y‖ ≤ K) (hXY : ‖X-Y‖ ≤ ε)
    {t : ℝ} (ht : 0 < t) :
    Estimate (flow X t) (1 + t • Y) (Real.exp (K*t)) (K^2*t^2 + t*ε) := by
  have hK := (norm_nonneg _).trans hX
  have hε := (norm_nonneg _).trans hXY
  have hw : Legal (fun _ : Fin 1 => X) .listed .free [(t,X)] :=
    legal_cons.mpr ⟨⟨⟨ht,trivial⟩,0,rfl⟩,legal_nil⟩
  constructor
  · simpa using (hw.endpoint_bounds zero_lt_one hK (fun _ => hX)).2
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hY ht.le)).trans
      ((by ring : 1+t*K = K*t+1).trans_le (Real.add_one_le_exp _))
  · have h₁ : ‖flow X t - (1 + t • X)‖ ≤ K^2*t^2*Real.exp (K*t) / 2 := by
      simpa using hw.remainder zero_lt_one hK (fun _ => hX)
    have h₂ : ‖(1 + t • X) - (1 + t • Y)‖ ≤ t*ε := by
      rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hXY ht.le
    rw [← dist_eq_norm] at h₁ h₂ ⊢
    refine (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [add_mul]
    exact add_le_add (half_le_self (by positivity))
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

theorem euler_estimate {K : ℝ} (hX : ‖X‖ ≤ K) (hY : ‖Y‖ ≤ K) (hXY : ‖X-Y‖ ≤ ε)
    (hn : 0 < n) :
    Estimate (NormedSpace.exp X) ((1 + (n:ℝ)⁻¹ • Y)^n) (Real.exp K) (K^2/n + ε) := by
  have h := (unit_step hX hY hXY (t := (n:ℝ)⁻¹) (by positivity)).pow n
  have he : flow X ((n:ℝ)⁻¹) ^ n = NormedSpace.exp X := by
    rw [flow,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      mul_inv_cancel₀ (by positivity),one_smul]
  rw [he,← Real.exp_nat_mul,show (n:ℝ)*(K*(n:ℝ)⁻¹) = K by field_simp,
    show (n:ℝ)*(K^2*((n:ℝ)⁻¹)^2 + (n:ℝ)⁻¹*ε) = K^2/n + ε by field_simp] at h
  exact h

theorem mass_power {B : Mat d} (hB : radius B < 1) :
    ∃ q : ℕ, 0 < q ∧ mass (B^q) < 1 := by
  rw [radius_eq] at hB
  obtain ⟨r,h₁,h₂⟩ := exists_between hB
  obtain ⟨C,hC,hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B h₁
  have ht : Tendsto (fun n : ℕ => B^n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr := (gelfandRadius_nonneg B).trans h₁.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => norm_nonneg _) (show (fun n : ℕ => ‖B^n‖) ≤ fun n => C*r^n from hpow)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr h₂).const_mul C
  have hm := (continuous_mass.tendsto _).comp ht
  rw [mass_zero] at hm
  exact ((eventually_gt_atTop 0).and (hm.eventually (gt_mem_nhds zero_lt_one))).exists

end Search
end OpenLoop
end
