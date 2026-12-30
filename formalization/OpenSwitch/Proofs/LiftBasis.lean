module

public import OpenSwitch.Proofs.ZeroReturn
public import OpenSwitch.Proofs.Positive
public import OpenSwitch.Proofs.Euler
/-! The rational basis and its dual used for positive coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Lift

def mean (d : ℕ) : ℚ := 1 / ((d:ℚ)+1)

theorem mean_pos (d : ℕ) : 0 < mean d := by unfold mean; positivity
theorem mean_le (d : ℕ) : mean d ≤ 1 := by
  rw [mean,div_le_iff₀ (by positivity)]
  simp

def dual (d : ℕ) : RatMat (d+1) :=
  Matrix.of fun i j => Fin.cases (mean d) (fun k : Fin d =>
    (if j = k.castSucc then 1 else 0) - mean d) i

@[simp] theorem S_zero (i : Fin (d+1)) : basisChange d i 0 = 1 := by simp [basisChange]

@[simp] theorem S_succ (i : Fin (d+1)) (k : Fin d) :
    basisChange d i k.succ =
      (if i = k.castSucc then 1 else 0) - (if i = Fin.last d then 1 else 0) := by
  simp [basisChange]

@[simp] theorem dual_zero (j : Fin (d+1)) : dual d 0 j = mean d := by simp [dual]

@[simp] theorem dual_succ (i : Fin d) (j : Fin (d+1)) :
    dual d i.succ j = (if j = i.castSucc then 1 else 0) - mean d := by simp [dual]

theorem dual_mul (d : ℕ) : dual d * basisChange d = 1 := by
  have hc : ((d:ℚ)+1)*mean d = 1 := by unfold mean; field_simp
  ext i j
  rw [Matrix.mul_apply]
  cases j using Fin.cases with
  | zero =>
    cases i using Fin.cases <;> simp [Finset.sum_sub_distrib,hc]
  | succ j =>
    simp only [S_succ,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    cases i using Fin.cases with
    | zero => simp [Ne.symm (Fin.succ_ne_zero j)]
    | succ i =>
      simp [Matrix.one_apply,Ne.symm (Fin.castSucc_ne_last i),eq_comm]

theorem det_ne (d : ℕ) : (basisChange d).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (dual_mul d)

theorem inv_eq (d : ℕ) : (basisChange d)⁻¹ = dual d := Matrix.inv_eq_left_inv (dual_mul d)

theorem S_mul_dual (d : ℕ) : basisChange d * dual d = 1 := by
  rw [← inv_eq,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne _))]

def S (d : ℕ) := realMat (basisChange d)
def T (d : ℕ) := realMat (dual d)

@[simp] theorem ST (d : ℕ) : S d * T d = 1 := by
  rw [S,T,← realMat_mul,S_mul_dual,realMat_one]

@[simp] theorem TS (d : ℕ) : T d * S d = 1 := by
  rw [S,T,← realMat_mul,dual_mul,realMat_one]

theorem S_inv (d : ℕ) : (S d)⁻¹ = T d := Matrix.inv_eq_left_inv (TS d)
theorem S_unit (d : ℕ) : IsUnit (S d) :=
  ⟨⟨S d,T d,ST d,TS d⟩,rfl⟩

theorem physical_eq (A : RatMat (d+1)) : realMat (physical A) = S d * realMat A * T d := by
  rw [physical,inv_eq,realMat_mul,realMat_mul]; rfl

theorem outer_conj {K : Type} [CommRing K] (A B : Matrix (Fin d) (Fin d) K)
    (x y : Fin d → K) :
    A * outer x y * B = outer (A.mulVec x) (Matrix.vecMul y B) := by
  exact (congrArg (· * B) (Matrix.mul_vecMulVec A x y)).trans
    (Matrix.vecMulVec_mul (A.mulVec x) y B)


theorem dual_entry (i j : Fin (d+1)) : |dual d i j| ≤ 1 := by
  have h := mean_pos d
  have h' := mean_le d
  rw [abs_le]
  cases i using Fin.cases with
  | zero => rw [dual_zero]; constructor <;> linarith
  | succ k => rw [dual_succ]; split <;> constructor <;> linarith

theorem S_entry (i j : Fin (d+1)) : |basisChange d i j| ≤ 1 := by
  cases j using Fin.cases with
  | zero => simp
  | succ k => rw [S_succ]; split <;> split <;> norm_num

theorem small_vectors (v : QVec d) {B : ℚ} (hB : 0 < B) :
    ∃ η₀ : ℚ, 0 < η₀ ∧ ∀ η : ℚ, 0 < η → η ≤ η₀ → ∀ f : QVec d, (∀ i, |f i| ≤ B) →
      ∀ j, 0 < (basisChange d).mulVec (liftedVector η v) j ∧
      0 < Matrix.vecMul (liftedVector η f) (basisChange d)⁻¹ j := by
  let K := ∑ i, (|v i|+B)
  have hk : 0 ≤ K := Finset.sum_nonneg fun i _ => by positivity
  have hkp : 0 < K+1 := by positivity
  refine ⟨mean d / (K+1),div_pos (mean_pos _) hkp,fun η hη hη' f hf j => ?_⟩
  have hηk : η*K < mean d := by linarith [(le_div_iff₀ hkp).mp hη']
  have h₁ : |∑ i, basisChange d j i.succ * (η * v i)| ≤ η*K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show K = _ from (rfl : K = ∑ i, (|v i|+B)),Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [abs_mul,abs_mul,abs_of_pos hη]
    exact (mul_le_of_le_one_left (by positivity) (S_entry _ _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB.le) hη.le)
  have h₂ : |∑ i, (η * f i) * dual d i.succ j| ≤ η*K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show K = _ from (rfl : K = ∑ i, (|v i|+B)),Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [abs_mul,abs_mul,abs_of_pos hη]
    exact (mul_le_of_le_one_right (by positivity) (dual_entry _ _)).trans
      (mul_le_mul_of_nonneg_left ((hf i).trans (le_add_of_nonneg_left (abs_nonneg _))) hη.le)
  simp only [inv_eq,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,liftedVector,
    Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,S_zero,dual_zero,one_mul]
  exact ⟨by linarith only [hηk,(abs_le.mp h₁).1,mean_le d],
    by linarith only [hηk,(abs_le.mp h₂).1]⟩

end Lift
end OpenLoop
end
