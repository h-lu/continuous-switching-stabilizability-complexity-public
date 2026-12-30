module

public import OpenSwitch.Proofs.RootCeiling
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
Form the determinant equation for a stationary value and bound its coefficient mass.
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


open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α] {R : Type} [CommRing R]

@[simp] theorem pair_C (w t : ℝ) (p : IPoly) : atPair w t (C p) = atReal t p := eval₂_C ..
@[simp] theorem real_C (t : ℝ) (z : ℤ) : atReal t (C z) = z := eval₂_C ..
@[simp] theorem real_X (t : ℝ) : atReal t X = t := eval₂_X ..
@[simp] theorem real_lift (w t : ℝ) (p : IPoly) : atPair w t (p.map C) = atReal w p := by
  change eval₂ (atReal t) w (p.map C) = _
  rw [eval₂_map]
  have he : (atReal t).comp C = Int.castRingHom ℝ := Subsingleton.elim .. 
  rw [he]; rfl

theorem pm_lift (p : IPoly) : mass (p.map C : BiPoly) ≤ mass p := by
  change (∑ i ∈ (p.map C : BiPoly).support, mass ((p.map C : BiPoly).coeff i)) ≤
    ∑ i ∈ p.support, mass (p.coeff i)
  simp only [coeff_map,mass_C]
  exact Finset.sum_le_sum_of_subset (support_map_subset ..)

def equation (A : Matrix α α IPoly) : Matrix α α BiPoly :=
  Matrix.diagonal (fun _ => C X) - A.map (fun p => p.map C)
def detLimit (s b : ℕ) := s.factorial * b ^ s

theorem mass_equation {A : Matrix α α IPoly} (h : ∀ i j, mass (A i j) ≤ n) :
    mass (equation A).det ≤ detLimit (Fintype.card α) (1+n) := by
  refine mass_det _ (fun i j => ?_)
  rw [equation,Matrix.sub_apply,sub_eq_add_neg]
  refine (Mass.add ..).trans (Nat.add_le_add ?_ ?_)
  · by_cases e : i = j <;> simp [e]
  · rw [Mass.neg,Matrix.map_apply]
    exact (pm_lift _).trans (h i j)

theorem equation_ne (A : Matrix α α IPoly) : (equation A).det ≠ 0 := by
  let B := A.map (eval 0)
  have he : (evalRingHom 0).mapMatrix (equation A) = B.charmatrix := by
    apply Matrix.ext
    intro i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,equation,Matrix.sub_apply,
      Matrix.map_apply,map_sub,Matrix.charmatrix_apply]
    refine congrArg₂ (· - ·) ?_ ?_
    · by_cases e : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq]
        change eval (0:IPoly) (C X) = X
        rw [eval_C]
      · simp [e]
    · change eval 0 ((A i j).map C) = C (eval 0 (A i j))
      rw [eval_map,← show C (0:ℤ) = (0:IPoly) by simp,eval₂_at_apply]
  intro h
  have hf := congrArg (evalRingHom 0) h
  rw [RingHom.map_det,he,map_zero] at hf
  exact B.charpoly_monic.ne_zero hf

theorem equation_zero {A : Matrix α α IPoly} {w t : ℝ} {x : α → ℝ} (hx : x ≠ 0)
    (h : ∀ i, t * x i = ∑ j, atReal w (A i j) * x j) :
    atPair w t (equation A).det = 0 := by
  rw [RingHom.map_det,Matrix.exists_mulVec_eq_zero_iff.symm]
  have he : (atPair w t).mapMatrix (equation A) =
      Matrix.diagonal (fun _ => t) - A.map (atReal w) := by
    apply Matrix.ext
    intro i j
    by_cases e : i = j <;> simp [equation,RingHom.mapMatrix_apply,e]
  rw [he]
  refine ⟨x,hx,?_⟩
  rw [Matrix.sub_mulVec,sub_eq_zero]
  ext i
  rw [Matrix.mulVec_diagonal]
  exact h i

end StrictReal
end OpenLoop
end
