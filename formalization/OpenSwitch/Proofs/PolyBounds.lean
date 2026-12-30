module

public import Statement
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! A degree-dependent bound on monomials and evaluation of a homogeneous family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Rounding

variable {q ν : ℕ} {R δ x₁ y₁ x₂ y₂ : ℝ}

structure Close (R δ : ℝ) (k : ℕ) (x y : ℝ) : Prop where
  xbound : |x| ≤ R^k
  ybound : |y| ≤ R^k
  diff : |x-y| ≤ δ * k * R^k

theorem Close.unit (R δ : ℝ) : Close R δ 0 1 1 := by constructor <;> simp

theorem Close.mul (h₁ : Close R δ n x₁ y₁) (h₂ : Close R δ m x₂ y₂) :
    Close R δ (n+m) (x₁*x₂) (y₁*y₂) := by
  have hR := (abs_nonneg _).trans h₁.xbound
  constructor
  · rw [abs_mul,pow_add]
    exact mul_le_mul h₁.xbound h₂.xbound (abs_nonneg _) hR
  · rw [abs_mul,pow_add]
    exact mul_le_mul h₁.ybound h₂.ybound (abs_nonneg _) hR
  · rw [show x₁*x₂-y₁*y₂ = (x₁-y₁)*x₂ + y₁*(x₂-y₂) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,Nat.cast_add,pow_add]
    exact le_trans (add_le_add (mul_le_mul h₁.diff h₂.xbound (abs_nonneg _)
        ((abs_nonneg _).trans h₁.diff)) (mul_le_mul h₁.ybound h₂.diff (abs_nonneg _) hR))
      (le_of_eq (by ring))

theorem Close.pow (h : Close R δ 1 x₁ y₁) (k : ℕ) : Close R δ k (x₁^k) (y₁^k) := by
  induction k with
  | zero => simpa using Close.unit R δ
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem monomial {x y : Vec q} (h : ∀ i, Close R δ 1 (x i) (y i)) (α : Fin q →₀ ℕ)
    (s : Finset (Fin q)) :
    Close R δ (∑ i ∈ s, α i) (∏ i ∈ s, x i ^ α i) (∏ i ∈ s, y i ^ α i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Close.unit R δ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact ((h i).pow _).mul ih

abbrev Poly (q : ℕ) := MvPolynomial (Fin q) ℤ

def height (F : Poly q) := ∑ α ∈ F.support, |(F.coeff α : ℝ)|
def weight (ν : ℕ) (F : Poly q) := 1 + (ν:ℝ)*2^ν*height F
def size (x : Vec q) := 1 + ∑ i, x i
def epsilon (ν : ℕ) (F : Poly q) (x : Vec q) := (100 * weight ν F * size x^(ν+1))⁻¹

theorem diff_eval {F : Poly q} (hF : ∀ α ∈ F.support, (∑ i, α i) = ν)
    {x y : Vec q} (h : ∀ i, Close R δ 1 (x i) (y i)) :
    |evalZ F x - evalZ F y| ≤ height F * (δ * ν * R^ν) := by
  rw [evalZ,evalZ,MvPolynomial.eval₂_eq',MvPolynomial.eval₂_eq',← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [height,Finset.sum_mul]
  refine Finset.sum_le_sum fun α hα => ?_
  have hd := (monomial h α Finset.univ).diff
  rw [hF _ hα] at hd
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

theorem eval_scale {F : Poly q} (hF : ∀ α ∈ F.support, (∑ i, α i) = ν)
    (x : Vec q) (a : ℝ) : evalZ F (a • x) = a^ν * evalZ F x := by
  rw [evalZ,evalZ,MvPolynomial.eval₂_eq',MvPolynomial.eval₂_eq',Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,hF _ hα]
  ring

theorem eval_int (P : Poly q) (n : Fin q → ℤ) :
    evalZ P (fun i => n i) = (MvPolynomial.eval n P : ℤ) := by
  rw [evalZ,MvPolynomial.eval₂_eq,MvPolynomial.eval_eq]
  simp

def point (n : Fin q → ℕ) := Real.pi • (Fin.cons 1 (fun i => (n i:ℝ)) : Vec (q+1))

variable {P : Poly (q+1)} {F : ℕ → Poly (q+1)}

theorem rounded_eval (hF : HomogeneousFamily ν P F) (e : ℕ) (n : Fin q → ℕ) :
    evalZ (F e) (point n) =
      Real.pi^ν * ((MvPolynomial.eval (Fin.cons (e:ℤ) (fun i => (n i:ℤ))) P:ℤ):ℝ) := by
  rw [point,eval_scale (hF.2 e).1,(hF.2 e).2,← eval_int]
  congr 2
  ext i; cases i using Fin.cases <;> simp

theorem rounded_root (hF : HomogeneousFamily ν P F) (e : ℕ) (n : Fin q → ℕ)
    (he : |evalZ (F e) (point n)| < 1) :
    MvPolynomial.eval (Fin.cons (e:ℤ) (fun i => (n i:ℤ))) P = 0 := by
  by_contra h
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [rounded_eval hF,abs_mul,abs_of_pos (pow_pos Real.pi_pos _)] at he
  exact he.not_ge (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp)
    (by exact_mod_cast Int.one_le_abs h))

end Rounding
end OpenLoop
end
