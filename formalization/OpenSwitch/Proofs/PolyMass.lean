module

public import OpenSwitch.Proofs.Sparse
public import Mathlib.Algebra.Polynomial.Degree.Support

/-!
Estimate coefficient sums under polynomial operations and determinants.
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

class Mass (R : Type) [CommRing R] where
  mass : R → ℕ
  zero : mass 0 = 0
  one : mass 1 = 1
  neg : ∀ x, mass (-x) = mass x
  add : ∀ x y, mass (x+y) ≤ mass x + mass y
  mul : ∀ x y, mass (x*y) ≤ mass x * mass y

export Mass (mass)
attribute [simp] Mass.zero Mass.one Mass.neg
instance : Mass ℤ := ⟨Int.natAbs,rfl,rfl,Int.natAbs_neg,Int.natAbs_add_le,
  fun a b => (Int.natAbs_mul a b).le⟩
@[simp] theorem mass_int (x : ℤ) : mass x = x.natAbs := rfl

variable {R α : Type} [CommRing R] [Mass R]
theorem mass_sum (s : Finset α) (f : α → R) : mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (Mass.add ..).trans (Nat.add_le_add_left ih _)

theorem mass_prod (s : Finset α) (f : α → R) : mass (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mass (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h]
    exact (Mass.mul ..).trans (Nat.mul_le_mul_left _ ih)

theorem mass_det [Fintype α] [DecidableEq α] (A : Matrix α α R)
    (h : ∀ i j, mass (A i j) ≤ n) :
    mass A.det ≤ (Fintype.card α).factorial * n ^ Fintype.card α := by
  rw [Matrix.det_apply']
  refine (mass_sum ..).trans ?_
  have hs (σ : Equiv.Perm α) : mass ((↑(Equiv.Perm.sign σ) : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  refine (Finset.sum_le_card_nsmul _ _ (n ^ Fintype.card α) ?_).trans (by simp [Fintype.card_perm])
  intro σ _
  refine (Mass.mul ..).trans ?_
  rw [hs,one_mul]
  exact (mass_prod ..).trans (Finset.prod_le_pow_card _ _ n fun i _ => h _ _)

def pm (p : R[X]) := ∑ i ∈ p.support, mass (p.coeff i)

theorem pm_add (p q : R[X]) : pm (p+q) ≤ pm p + pm q := by
  have he {a : R[X]} (ha : a.support ⊆ p.support ∪ q.support) :
      pm a = ∑ i ∈ p.support ∪ q.support, mass (a.coeff i) :=
    Finset.sum_subset ha fun i _ hi => by rw [notMem_support_iff.mp hi,Mass.zero]
  rw [he (Finset.subset_union_left (s₁ := p.support) (s₂ := q.support)),
    he (Finset.subset_union_right (s₁ := p.support) (s₂ := q.support)),← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum_of_subset support_add).trans (Finset.sum_le_sum fun i _ => by
    rw [coeff_add]; apply Mass.add)

theorem pm_sum (s : Finset α) (f : α → R[X]) : pm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [pm]
  | insert a s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (pm_add ..).trans (Nat.add_le_add_left ih _)

theorem pm_mono (k : ℕ) (a : R) : pm (monomial k a) = mass a := by
  by_cases h : a = 0
  · simp [h,pm]
  · simp [pm,support_monomial _ h]

theorem pm_mul (p q : R[X]) : pm (p*q) ≤ pm p * pm q := by
  conv => lhs; rw [p.as_sum_support,q.as_sum_support,Finset.sum_mul]
  change _ ≤ (∑ i ∈ p.support, mass (p.coeff i)) * (∑ j ∈ q.support, mass (q.coeff j))
  rw [Finset.sum_mul]
  refine (pm_sum ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine (pm_sum ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial,pm_mono]
  apply Mass.mul

instance : Mass R[X] where
  mass := pm
  zero := by simp [pm]
  one := by simpa using pm_mono 0 (1 : R)
  neg := fun p => by simp [pm]
  add := pm_add
  mul := pm_mul

@[simp] theorem mass_monomial (k : ℕ) (a : R) : mass (monomial k a) = mass a := pm_mono ..
@[simp] theorem mass_C (a : R) : mass (C a) = mass a := pm_mono 0 a
@[simp] theorem mass_X : mass (X : R[X]) = 1 := (pm_mono 1 (1:R)).trans Mass.one

theorem mass_coeff (p : R[X]) (i : ℕ) : mass (p.coeff i) ≤ mass p := by
  by_cases h : i ∈ p.support
  · exact Finset.single_le_sum (f := fun j => mass (p.coeff j)) (fun _ _ => Nat.zero_le _) h
  · rw [notMem_support_iff.mp h,Mass.zero]; exact Nat.zero_le _

end StrictReal
end OpenLoop
end
