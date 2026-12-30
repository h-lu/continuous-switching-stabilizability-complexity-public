module

public import OpenSwitch.Proofs.LiftBasis
/-! Uniform strict positivity of all physical off-diagonal entries. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Lift

variable {K : Type} [Field K] {A : Matrix (Fin d) (Fin d) K} {a : K}

@[simp] theorem aux_zero (j : Fin (d+1)) : auxiliary a A 0 j = 0 := by simp [auxiliary]
@[simp] theorem aux_succ_zero (i : Fin d) : auxiliary a A i.succ 0 = 0 := by simp [auxiliary]
@[simp] theorem aux_succ (i j : Fin d) :
    auxiliary a A i.succ j.succ = (A - a • 1) i j := by simp [auxiliary]

theorem realMat_auxiliary (a : ℚ) (A : RatMat d) :
    realMat (auxiliary a A) = auxiliary (a:ℝ) (realMat A) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [realMat,Matrix.one_apply,apply_ite]
  split <;> simp_all

theorem aux_shift (a : ℚ) (A : RatMat d) :
    auxiliary a A = auxiliary 0 A + a •
      (outer (unit 0) (unit 0) - (1 : RatMat (d+1))) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [outer,unit,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _),sub_eq_add_neg]

theorem physical_out (v f : QVec (d+1)) :
    physical (outer v f - 1) =
      outer ((basisChange d).mulVec v) (Matrix.vecMul f (basisChange d)⁻¹) - 1 := by
  rw [physical,mul_sub,sub_mul,outer_conj,mul_one,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne _))]

theorem physical_aux (a : ℚ) (A : RatMat d) (i j : Fin (d+1)) (hne : i ≠ j) :
    physical (auxiliary a A) i j = physical (auxiliary 0 A) i j + a * mean d := by
  have he : physical (auxiliary a A) = physical (auxiliary 0 A) +
      a • physical (outer (unit 0) (unit 0) - (1 : RatMat (d+1))) := by
    rw [aux_shift]
    unfold physical
    rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  rw [he,physical_out,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    Matrix.one_apply_ne hne,sub_zero,outer,Matrix.of_apply,inv_eq]
  simp [Matrix.mulVec,Matrix.vecMul,dotProduct,unit]

theorem large_shift (L : Table m d) :
    ∃ a₀ : ℕ, 0 < a₀ ∧ ∀ a : ℕ, a₀ ≤ a → ∀ i, StrictMetzler
      (realMat (physical (auxiliary (a:ℚ) (L i)))) := by
  let F := fun p : Fin m × Fin (d+1) × Fin (d+1) =>
    -(physical (auxiliary 0 (L p.1)) p.2.1 p.2.2) / mean d
  obtain ⟨k,hk⟩ := Set.finite_range F |>.bddAbove
  obtain ⟨a₀,ha⟩ := exists_nat_gt (max 0 k)
  have ha' : (0:ℚ) < a₀ := lt_of_le_of_lt (le_max_left _ _) ha
  refine ⟨a₀,by exact_mod_cast ha',fun a he i j l hne => ?_⟩
  have hh : F (i,j,l) < (a:ℚ) :=
    ((hk (Set.mem_range_self (i,j,l))).trans (le_max_right _ _)).trans_lt
      (ha.trans_le (by exact_mod_cast he))
  change (0:ℝ) < ((physical (auxiliary (a:ℚ) (L i)) j l : ℚ) : ℝ)
  rw [physical_aux _ _ j l hne,add_comm]
  exact_mod_cast neg_lt_iff_pos_add.mp ((div_lt_iff₀ (mean_pos _)).mp hh)

theorem lift_metzler {L : Table m d} {a : ℕ} {η : ℚ} {v f : QVec d}
    (ha : ∀ i, StrictMetzler (realMat (physical (auxiliary (a:ℚ) (L i)))))
    (h : ∀ j, 0 < (basisChange d).mulVec (liftedVector η v) j ∧
      0 < Matrix.vecMul (liftedVector η f) (basisChange d)⁻¹ j) :
    ∀ i, StrictMetzler (realize (liftTable L a η v f) i) := by
  intro i
  cases i using Fin.lastCases with
  | cast i => simpa [realize,liftTable] using ha i
  | last =>
    intro j k hjk
    rw [realize,liftTable,append_last,physical_out]
    simp only [realMat,Matrix.map_apply,
      Matrix.sub_apply,Matrix.one_apply_ne hjk,sub_zero,outer,Matrix.of_apply]
    exact_mod_cast mul_pos (h j).1 (h k).2

end Lift
end OpenLoop
end
