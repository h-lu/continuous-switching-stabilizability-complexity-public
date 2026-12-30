module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import OpenSwitch.Proofs.Binary

/-!
Bound determinants of integer matrices and the size of scaled Cramer witnesses.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Timed
abbrev IntMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

theorem det_natAbs {A : IntMat n} {x : ℕ} (h : ∀ i j, (A i j).natAbs ≤ x) :
    A.det.natAbs ≤ n.factorial*x^n := by
  have hh : ∀ i j, AbsoluteValue.abs (A i j) ≤ (x:ℤ) := by
    intro i j
    change |A i j| ≤ _
    rw [← Int.natCast_natAbs]
    exact_mod_cast h i j
  have he := Matrix.det_le hh
  rw [Fintype.card_fin,nsmul_eq_mul] at he
  change |A.det| ≤ _ at he
  rw [← Int.natCast_natAbs] at he
  exact_mod_cast he

def detBits (n e : ℕ) := (n+e)*n + 1

theorem det_bound {A : IntMat n} {e : ℕ} (h : ∀ i j, (A i j).natAbs ≤ 2^e) :
    A.det.natAbs.size ≤ detBits n e := by
  apply le_trans (Nat.size_le_size ((det_natAbs h).trans
    (Nat.mul_le_mul_right _ (Nat.factorial_le_pow n))))
  have hl : n^n ≤ (2^n)^n := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  refine (Nat.size_le_size (Nat.mul_le_mul_right _ hl)).trans ?_
  rw [← mul_pow,← pow_add,← pow_mul,Nat.size_pow]
  exact le_rfl

def castIntMat (A : IntMat n) : Mat n := A.map fun x => (x:ℝ)

theorem cramer_scale (A : IntMat n) (b : Fin n → ℤ) (x : Vec n)
    (h : (castIntMat A).mulVec x = fun i => (b i:ℝ)) (i : Fin n) :
    (A.cramer b i : ℝ) = (castIntMat A).det * x i := by
  have he : (castIntMat A).cramer (fun i => (b i:ℝ)) = (castIntMat A).det • x := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec,Matrix.one_mulVec]
  have hh := congrFun he i
  rw [Matrix.cramer_apply] at hh
  rw [Matrix.cramer_apply,Int.cast_det]
  have hm : (A.updateCol i b).map (fun a => (a:ℝ)) =
      (castIntMat A).updateCol i (fun i => (b i:ℝ)) := by
    ext j k
    by_cases hk : k = i <;> simp [castIntMat,hk]
  rw [hm]
  exact hh

theorem cramer_short (A : IntMat n) (b : Fin n → ℤ) {e : ℕ}
    (ha : ∀ i j, (A i j).natAbs ≤ 2^e)
    (hb : ∀ i, (b i).natAbs ≤ 2^e) (i : Fin n) :
    (A.cramer b i).natAbs.size ≤ detBits n e := by
  rw [Matrix.cramer_apply]
  refine det_bound ?_
  intro j k
  by_cases hk : k = i
  · subst k; simpa using hb j
  · simpa [Matrix.updateCol_apply,hk] using ha j k
end Timed

end OpenLoop
end
