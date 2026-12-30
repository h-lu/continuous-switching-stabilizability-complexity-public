module

public import OpenSwitch.Proofs.VectorTime
public import OpenSwitch.Proofs.GraphComplete

/-!
Subtract the threshold from each entry to turn the simplex test into a short negative witness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Timed
open ArrowProof

def adjusted (M : RatMat n) (a b : ℚ) : RatMat n := Matrix.of fun i j => M i j-a*b

theorem adjusted_quad (M : RatMat n) (a b : ℚ) {p : Vec n} (hp : Simplex p) :
    quad (realMat (adjusted M a b)) p = quad (realMat M) p - (a:ℝ)*b := by
  have he (i : Fin n) :
      (realMat (adjusted M a b)).mulVec p i = (realMat M).mulVec p i - (a:ℝ)*b := by
    simp [Matrix.mulVec,dotProduct,adjusted,realMat,sub_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,hp.2]
  simp only [quad,he,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2,one_mul]

theorem adjusted_min (hn : 0 < n) (M : RatMat n) (a b : ℚ) :
    minimumQ (realMat M) < (a:ℝ)*b ↔ minimumQ (realMat (adjusted M a b)) < 0 := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := minimizer_exists hn (realMat M)
    refine lt_of_le_of_lt ((minimumQ_least hn _).2 ⟨p,hp,rfl⟩) ?_
    rw [adjusted_quad M a b hp,he]
    exact sub_neg.mpr h
  · intro h
    obtain ⟨p,hp,he⟩ := minimizer_exists hn (realMat (adjusted M a b))
    rw [← he,adjusted_quad M a b hp] at h
    exact ((minimumQ_least hn _).2 ⟨p,hp,rfl⟩).trans_lt (sub_neg.mp h)

theorem sym_cast {M : RatMat n} (h : Symmetric M) : Symmetric (realMat M) :=
  fun i j => congrArg Rat.cast (h i j)

theorem short_witness {M : RatMat n} {a b : ℚ} (hn : 0 < n) (hs : Symmetric M)
    (h : minimumQ (realMat M) < (a:ℝ)*b) :
    ∃ y : Bits, y.length ≤ budget (adjusted M a b) ∧
      pairing (adjusted M a b) (vector n y) < 0 := by
  have hm : Symmetric (adjusted M a b) := fun i j => by simp [adjusted,hs i j]
  obtain ⟨z,hz,he⟩ := short_negative hn (sym_cast hm) ((adjusted_min hn M a b).mp h)
  refine ⟨vectorCode z,vector_bound hz,?_⟩
  rw [vector_code]
  rw [← pairing_eq] at he
  exact_mod_cast he

theorem any_witness {M : RatMat n} {a b : ℚ} (hn : 0 < n) {y : Bits}
    (h : pairing (adjusted M a b) (vector n y) < 0) :
    minimumQ (realMat M) < (a:ℝ)*b := by
  refine (adjusted_min hn _ _ _).mpr (lt_of_not_ge fun hnon => ?_)
  have he : (pairing (adjusted M a b) (vector n y) : ℝ) < 0 := by exact_mod_cast h
  rw [pairing_eq] at he
  have hh := quad_ge_scaled (M := realMat (adjusted M a b))
    (h := minimumQ (realMat (adjusted M a b)))
    (fun p hp => (minimumQ_least hn _).2 ⟨p,hp,rfl⟩)
    (z := fun i => (vector n y i : ℝ)) (by intro i; positivity)
  exact he.not_ge ((mul_nonneg hnon (sq_nonneg _)).trans hh)

theorem array_realize (M : RatMat n) (a b : ℚ) :
    realize (array M a b) = arrows (realMat M) a b := by
  funext i
  simp only [realize,array,realMat_arrow,arrows]
  congr 1
  funext k
  simp [unit,apply_ite]

def ArrowTest (P : Problem) :=
  ∀ {n : ℕ} (M : RatMat n) (a b : ℚ), 0 < n → Symmetric M → b ≤ a → 0 < b →
    (P n (n+1) (array M a b) ↔ minimumQ (realMat M) < (a:ℝ)*b)

theorem staticArrow : ArrowTest constantProblem := by
  intro n M a b hn hm hab hb
  rw [constantProblem,array_realize]
  exact (arrow_test hn (sym_cast hm) (by exact_mod_cast hab) (by exact_mod_cast hb)).1

theorem switchArrow (u : Control) : ArrowTest (switching u .free) := by
  intro n M a b hn hm hab hb
  rw [switching,array_realize]
  exact (arrow_test hn (sym_cast hm) (by exact_mod_cast hab) (by exact_mod_cast hb)).2 u

end Timed

end OpenLoop
end
