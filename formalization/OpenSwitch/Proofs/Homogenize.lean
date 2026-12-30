module

public import OpenSwitch.Proofs.Realization
public import OpenSwitch.Proofs.PolyBounds
public import OpenSwitch.Proofs.Arithmetic
/-! Specializing the parameter and homogenizing in a fixed finite exponent set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Coefficient

variable {q ν : ℕ}
open MvPolynomial

theorem rat_finset_pr {α ι : Type} [Primcodable α] (s : Finset ι) (F : ι → α → ℚ)
    (h : ∀ i ∈ s, Primrec (F i)) : Primrec fun e => ∑ i ∈ s, F i e := by
  induction s using Finset.induction_on with
  | empty => simpa using (Primrec.const (α := α) (0:ℚ))
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert,Finset.sum_insert hi] at h ⊢
    exact Primrec.rat_add.comp h.1 (ih h.2)

def tailDeg (α : Fin (q+1) →₀ ℕ) := ∑ i : Fin q, α i.succ

def liftPow (ν : ℕ) (α : Fin (q+1) →₀ ℕ) : Fin (q+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (ν - tailDeg α) fun i => α i.succ)

@[simp] theorem lift_zero (α : Fin (q+1) →₀ ℕ) : liftPow ν α 0 = ν - tailDeg α := by
  simp [liftPow]
@[simp] theorem lift_succ (α : Fin (q+1) →₀ ℕ) (i : Fin q) : liftPow ν α i.succ = α i.succ := by
  simp [liftPow]

variable (P : MvPolynomial (Fin (q+1)) ℤ)
def deg := P.support.sup tailDeg + 1

def specializeAt (e : ℕ) : MvPolynomial (Fin (q+1)) ℤ :=
  ∑ α ∈ P.support, monomial (liftPow (deg P) α) (P.coeff α * (e:ℤ)^(α 0))

theorem coeff_eq (e : ℕ) (β : Fin (q+1) →₀ ℕ) : (specializeAt P e).coeff β =
    ∑ α ∈ P.support, if liftPow (deg P) α = β then P.coeff α * (e:ℤ)^(α 0) else 0 := by
  simp only [specializeAt,coeff_sum,coeff_monomial]

theorem supp_le (e : ℕ) :
    (specializeAt P e).support ⊆ P.support.image (liftPow (deg P)) := by
  intro β h
  by_contra hn
  apply mem_support_iff.mp h
  rw [coeff_eq]
  exact Finset.sum_eq_zero fun α hα =>
    ite_eq_right (fun hβ => hn (Finset.mem_image.mpr ⟨α,hα,hβ⟩))

theorem coeff_pr (β : Fin (q+1) →₀ ℕ) :
    Primrec (fun e => ((specializeAt P e).coeff β:ℚ)) := by
  simp only [coeff_eq,Int.cast_sum,apply_ite Int.cast,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,Int.cast_zero]
  apply rat_finset_pr
  intro α _
  by_cases h : liftPow (deg P) α = β
  · simp only [ite_eq_left h]
    exact Primrec.rat_mul.comp (Primrec.const _) (Search.rat_pow_pr Primrec.rat_natCast
      (Primrec.const _))
  · simp only [ite_eq_right h]
    exact Primrec.const _

theorem family : HomogeneousFamily (deg P) P (specializeAt P) := by
  refine ⟨Nat.succ_pos _,fun e => ⟨?_,?_⟩⟩
  · intro β h
    obtain ⟨α,ha,rfl⟩ := Finset.mem_image.mp (supp_le P e h)
    rw [Fin.sum_univ_succ,lift_zero]
    simp only [lift_succ]
    exact Nat.sub_add_cancel (le_trans (Finset.le_sup (f := tailDeg) ha) (Nat.le_succ _))
  · intro x
    unfold evalZ
    change eval₂Hom (Int.castRingHom ℝ) (Fin.cons (1 : ℝ) x) (specializeAt P e) = _
    rw [specializeAt,map_sum,eval₂_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    change eval₂ (Int.castRingHom ℝ) (Fin.cons (1 : ℝ) x)
      (monomial _ _) = _
    rw [eval₂_monomial,Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_succ,mul_assoc]

end Coefficient
end OpenLoop
end
