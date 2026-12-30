module

public import OpenSwitch.Proofs.Eliminant

/-!
Prove strict positivity of every coefficient in the product of the real and conjugate pair
factors.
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

def Full (d : ℕ) (p : Uni) := p.natDegree ≤ d ∧ ∀ j ≤ d, 0 < p.coeff j

namespace Full
variable {p q : Uni}
theorem nn (h : Full d p) (j : ℕ) : 0 ≤ p.coeff j := by
  by_cases e : j ≤ d
  · exact (h.2 j e).le
  · rw [coeff_eq_zero_of_natDegree_lt (by have := h.1; omega)]

theorem product (h : Full n p) (k : Full m q) : Full (n+m) (p*q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 k.1),fun j hj => ?_⟩
  rw [coeff_mul]
  exact Finset.sum_pos' (fun a _ => mul_nonneg (h.nn _) (k.nn _))
    ⟨(j-m,min j m),Finset.mem_antidiagonal.mpr (by dsimp; omega),
      mul_pos (h.2 _ (by dsimp; omega)) (k.2 _ (by dsimp; omega))⟩

theorem positive (h : Full d p) {x : ℝ} (hx : 0 ≤ x) : 0 < p.eval x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h.1)]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (h.nn i) (pow_nonneg hx _))
    ⟨0,by simp,by simpa using h.2 0 (Nat.zero_le _)⟩
theorem one : Full 0 1 := by simp [Full]
end Full

def realFactor (a : ℂ) : Uni := X + C (-2*a.re)
def conjugateFactor (a b : ℂ) : Uni := X^2 + C (-2*(a.re+b.re))*X +
  C ((a.re+b.re)^2+(a.im-b.im)^2)

theorem real_degree (a : ℂ) : (realFactor a).natDegree ≤ 1 :=
  (natDegree_add_le ..).trans (by simp only [natDegree_X,natDegree_C]; decide)
theorem quad_degree (a b : ℂ) : (conjugateFactor a b).natDegree ≤ 2 := by
  unfold conjugateFactor
  refine (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
    (max_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; decide))))
    (by rw [natDegree_C]; decide))

theorem real_full {a : ℂ} (h : a.re < 0) : Full 1 (realFactor a) := by
  refine ⟨real_degree _,fun j hj => ?_⟩
  interval_cases j <;> simp [realFactor]
  linarith

theorem quad_full {a b : ℂ} (h : a.re < 0) (k : b.re < 0) : Full 2 (conjugateFactor a b) := by
  refine ⟨quad_degree ..,fun j hj => ?_⟩
  interval_cases j <;> simp only [conjugateFactor,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C] <;> norm_num <;>
    nlinarith [sq_nonneg (a.im-b.im),sq_pos_of_neg (by linarith : a.re+b.re < 0)]

def mixedFactor (a : ℂ) : List ℂ → Uni
  | [] => 1
  | b::l => conjugateFactor a b * mixedFactor a l

def pairProduct : List ℂ → Uni
  | [] => 1
  | a::l => realFactor a * mixedFactor a l * pairProduct l

theorem mixed_degree (a : ℂ) (l : List ℂ) : (mixedFactor a l).natDegree ≤ 2*l.length := by
  induction l with
  | nil => simp [mixedFactor]
  | cons b l ih =>
    rw [mixedFactor,List.length_cons]
    exact natDegree_mul_le.trans ((Nat.add_le_add (quad_degree a b) ih).trans (by omega))

theorem pair_degree (l : List ℂ) : (pairProduct l).natDegree ≤ l.length^2 := by
  induction l with
  | nil => simp [pairProduct]
  | cons a l ih =>
    rw [pairProduct,List.length_cons]
    refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (real_degree a) (mixed_degree a l))) ih).trans ?_)
    nlinarith

theorem mixed_full {a : ℂ} {l : List ℂ} (ha : a.re < 0) (h : ∀ z ∈ l, z.re < 0) :
    Full (2*l.length) (mixedFactor a l) := by
  induction l with
  | nil => exact Full.one
  | cons b l ih =>
    rw [mixedFactor,List.length_cons,show 2*(l.length+1)=2+2*l.length by omega]
    exact (quad_full ha (h b (by simp))).product (ih fun _ e => h _ (List.mem_cons_of_mem _ e))

theorem pair_full {l : List ℂ} (h : ∀ z ∈ l, z.re < 0) : Full (l.length^2) (pairProduct l) := by
  induction l with
  | nil => exact Full.one
  | cons a l ih =>
    have ha := h a (by simp)
    have he : ∀ z ∈ l, z.re < 0 := fun _ e => h _ (List.mem_cons_of_mem _ e)
    rw [pairProduct,List.length_cons,show (l.length+1)^2 = 1+2*l.length+l.length^2 by ring]
    exact ((real_full ha).product (mixed_full ha he)).product (ih he)

end Decision
end OpenLoop
end
