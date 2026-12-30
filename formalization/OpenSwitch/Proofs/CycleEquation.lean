module

public import OpenSwitch.Proofs.HubVector

/-!
Propagate an eigenvector around the weighted cycles and recover it from the scalar equation.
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


def walk (p : Fin m → ℂ) (q : Route m) (k : ℕ) :=
  ∏ j ∈ Finset.range k, if h : j < 11 then p (q ⟨j,h⟩) else 1
variable {c : Route m → ℂ} {p : Fin m → ℂ} {x : Hub m → ℂ} {z : ℂ}

@[simp] theorem walk0 (p : Fin m → ℂ) (q : Route m) : walk p q 0 = 1 := by simp [walk]
theorem walk_more (p : Fin m → ℂ) (q : Route m) (j : Fin 11) :
    walk p q (j.val+1) = walk p q j.val * p (q j) := by
  rw [walk,Finset.prod_range_succ,dite_eq_left j.isLt]
  rfl
theorem walk_end (p : Fin m → ℂ) (q : Route m) :
    walk p q 11 = ∏ j, p (q j) := by
  rw [walk,← Fin.prod_univ_eq_prod_range]
  simp

def Propagates (c : Route m → ℂ) (p : Fin m → ℂ) (z : ℂ) (x : Hub m → ℂ) :=
  ∀ (q : Route m) (j : Fin 11), z^(j.val+1)*x (some (q,j)) = c q * walk p q j * x none

theorem propagates (h : ∀ i, action c p x i = z * x i) : Propagates c p z x := by
  intro q j
  induction j using Fin.induction with
  | zero => simpa [begin_action] using (h (some (q,0))).symm
  | succ i ih =>
    have he := (h (some (q,i.succ))).symm
    rw [more_action] at he
    change z ^ (i.castSucc.val+1+1) * _ = c q * walk p q (i.castSucc.val+1) * _
    rw [walk_more,pow_succ,mul_assoc,he]
    linear_combination p (q i.castSucc) * ih

theorem at_center (h : Propagates c p z x) :
    z^11 * action c p x none = (∑ q, c q * ∏ j, p (q j)) * x none := by
  rw [center_action,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have he := h q (Fin.last 10)
  rw [← walk_end,show walk p q 11 = _ from walk_more p q (Fin.last 10)]
  rw [mul_left_comm,show z^11*x (some (q,Fin.last 10)) = _ from he]
  ring

theorem scalar_eq (hx : x ≠ 0) (hz : z ≠ 0) (h : ∀ i, action c p x i = z * x i) :
    z ^ 12 = ∑ q, c q * ∏ j, p (q j) := by
  have he := propagates h
  have h0 : x none ≠ 0 := by
    intro h0
    apply hx
    ext i : 1
    rcases i with _ | ⟨q,j⟩
    · exact h0
    · have hv := he q j
      rw [h0,mul_zero] at hv
      exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hz)
  apply mul_right_cancel₀ h0
  rw [← at_center he,h,pow_succ,mul_assoc]

theorem scalar_vec (hz : z ≠ 0) (h : z ^ 12 = ∑ q, c q * ∏ j, p (q j)) :
    ∃ y, y ≠ 0 ∧ ∀ i, action c p y i = z * y i := by
  let y : Hub m → ℂ
    | none => 1
    | some (q,j) => (c q * walk p q j) / z^(j.val+1)
  have h0 : y none = 1 := rfl
  have he : Propagates c p z y := by
    intro q j
    rw [h0,mul_one]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hz)
  refine ⟨y,fun e => one_ne_zero (h0.symm.trans (congrFun e none)),?_⟩
  rintro (_|⟨q,j⟩)
  · apply mul_left_cancel₀ (pow_ne_zero 11 hz)
    rw [at_center he,← h,pow_succ,mul_assoc]
  cases j using Fin.cases with
  | zero => simpa [begin_action] using (he q 0).symm
  | succ i =>
    rw [more_action]
    apply mul_left_cancel₀ (pow_ne_zero (i.val+1) hz)
    rw [← mul_assoc _ z,← pow_succ,mul_left_comm]
    change p (q i.castSucc) * (z ^ (i.castSucc.val+1) * _) = z ^ (i.succ.val+1) * _
    rw [he,he,show walk p q i.succ.val = _ from walk_more p q i.castSucc]
    ring

end StrictReal
end OpenLoop
end
