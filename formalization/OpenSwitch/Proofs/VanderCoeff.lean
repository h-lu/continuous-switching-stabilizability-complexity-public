module

public import OpenSwitch.Proofs.PolynomialLine

/-!
Recover a coefficient by Vandermonde interpolation and preserve the degree bound in the other
variables.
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


open Polynomial
def grid (n : ℕ) : Mat (n+1) := Matrix.vandermonde fun i => (i.val:ℝ)

def replaceGrid (n j : ℕ) (f : ℝ → ℝ) : Mat (n+1) :=
  Matrix.of fun a b => if b.val = j then f a.val else grid n a b

def takeCoeff (n : ℕ) (f : ℝ → ℝ) (j : ℕ) :=
  if j ≤ n then (replaceGrid n j f).det / (grid n).det else 0

theorem grid_ne (n : ℕ) : (grid n).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr
  fun _ _ h => Fin.ext (Nat.cast_injective (R:=ℝ) h)

theorem extract_coeff {p : Uni} (h : p.natDegree ≤ n) (j : ℕ) :
    takeCoeff n (fun t => p.eval t) j = p.coeff j := by
  unfold takeCoeff
  split
  · next hj =>
    let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    let v : Vec (n+1) := fun k => p.coeff k.val
    let b : Vec (n+1) := fun k => p.eval k.val
    have hu : replaceGrid n j (fun t => p.eval t) = (grid n).updateCol i b := by
      ext x y
      simp only [replaceGrid,Matrix.of_apply,Matrix.updateCol_apply,Fin.ext_iff,i,b]
    have he : (grid n).mulVec v = b := by
      funext x
      simp only [Matrix.mulVec,dotProduct,b,v,grid,Matrix.vandermonde_apply]
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le h),← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    rw [hu,← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,← he,
      Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
      Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (grid_ne n)]
  · next hj => exact (coeff_eq_zero_of_natDegree_lt (h.trans_lt (lt_of_not_ge hj))).symm

theorem Line.take {F : ℝ → ℝ → ℝ} (h : ∀ t, Line d (fun x => F x t)) (m j : ℕ) :
    Line ((m+1)*d) (fun x => takeCoeff m (F x) j) := by
  unfold takeCoeff
  by_cases he : j ≤ m
  · simp only [he,ite_true]
    refine (Line.det (M:=fun x => replaceGrid m j (F x)) ?_).div _
    intro a b
    by_cases hb : b.val = j
    · simp only [replaceGrid,Matrix.of_apply,hb,ite_true]; apply h
    · simp only [replaceGrid,Matrix.of_apply,hb,ite_false]; apply Line.const
  · simp only [he,ite_false]; apply Line.const

theorem Regular.take {F : Vec n → ℝ → ℝ} (h : ∀ t, Regular d (fun x => F x t)) (m j : ℕ) :
    Regular ((m+1)*d) (fun x => takeCoeff m (F x) j) := by
  unfold takeCoeff
  by_cases he : j ≤ m
  · simp only [he,ite_true]
    refine (Regular.det (M:=fun x => replaceGrid m j (F x)) ?_).div _
    intro a b
    by_cases hb : b.val = j
    · simp only [replaceGrid,Matrix.of_apply,hb,ite_true]; apply h
    · simp only [replaceGrid,Matrix.of_apply,hb,ite_false]; apply Regular.const
  · simp only [he,ite_false]; apply Regular.const

def interpolate (n : ℕ) (f : ℝ → ℝ) : Uni :=
  ∑ i ∈ Finset.range (n+1), monomial i (takeCoeff n f i)

theorem interpolate_eq {p : Uni} {f : ℝ → ℝ} (hp : p.natDegree ≤ n)
    (h : ∀ t, p.eval t = f t) : interpolate n f = p := by
  rw [interpolate,← show (fun t => p.eval t) = f from funext h]
  simp only [extract_coeff hp]
  ext j
  simp only [finsetSum_coeff,coeff_monomial]
  by_cases hj : j ≤ n
  · simp [Finsupp.single_apply,Finset.mem_range,show j < n+1 by omega]
  · simp [Finsupp.single_apply,Finset.mem_range,show ¬ j < n+1 by omega,
      coeff_eq_zero_of_natDegree_lt (h:=show p.natDegree < j by omega)]

theorem Line.interpolated {f : ℝ → ℝ} (h : Line n f) :
    (interpolate n f).natDegree ≤ n ∧ (∀ t, (interpolate n f).eval t = f t) ∧
      ∀ j, takeCoeff n f j = (interpolate n f).coeff j := by
  obtain ⟨p,hp,he⟩ := h
  rw [interpolate_eq hp he]
  refine ⟨hp,he,fun j => ?_⟩
  rw [← show (fun t => p.eval t) = f from funext he,extract_coeff hp]

end Decision
end OpenLoop
end
