module

public import OpenSwitch.Proofs.NetTruth

/-!
Extend satisfying inputs to all gate variables and auxiliary witnesses, proving exact
equivalence.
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


def extra (x : ℕ → ℝ) (k : ℕ) : FormR → ℝ
  | .eq a b => (valueR x a - valueR x b)⁻¹
  | .lt a b => if k = 3 then √(valueR x b - valueR x a) else if k = 4 then
      √(valueR x a - valueR x b) else (√(valueR x b - valueR x a))⁻¹
  | _ => 0

def fill (x : ℕ → ℝ) (a : Address) : ℝ :=
  if a.1 = 0 then valueR x (Memo.decode Memo.zeroT a.2).1
  else if a.1 = 1 then indicator (holdsR x (Memo.decode Memo.zeroF a.2).1)
  else extra x a.1 (Memo.decode Memo.zeroF a.2).1

@[simp] theorem decT (e : ExprR) : Memo.decode Memo.zeroT (termCode e) = (e,[]) := by
  simpa using Memo.term_decode e []
@[simp] theorem decF (e : FormR) : Memo.decode Memo.zeroF (formulaCode e) = (e,[]) := by
  simpa using Memo.form_decode e []
@[simp] theorem fillName (x : ℕ → ℝ) (t : ExprR) : fill x (name t) = valueR x t := by
  simp [fill,name]
@[simp] theorem fillBit (x : ℕ → ℝ) (f : FormR) : fill x (bitVar f) = indicator (holdsR x f) := by
  simp [fill,bitVar]
theorem fillAux (x : ℕ → ℝ) (f : FormR) (k : ℕ) (hk : 2 ≤ k) :
    fill x (aux k f) = extra x k f := by
  simp [fill,aux,show k ≠ 0 by omega,show k ≠ 1 by omega]

theorem fillTree (x : ℕ → ℝ) (t : ExprR) : Meets (tree t) (fill x) := by
  induction t <;> simp [tree, *,integerGate,addGate,mulGate,val,term,valueR]
  ring

theorem fillEq (x : ℕ → ℝ) (a b : ExprR) :
    Meets (eqGate (name a) (name b) (bitVar (.eq a b)) (aux 2 (.eq a b))) (fill x) := by
  simp [eqGate,val,term,fillAux x _ 2 (by decide),extra,holdsR,indicator]
  by_cases h : valueR x a = valueR x b
  · simp [h]
  · simp [h]
    have := mul_inv_cancel₀ (sub_ne_zero.mpr h)
    linarith

theorem fillLt (x : ℕ → ℝ) (a b : ExprR) :
    Meets (ltGate (name a) (name b) (bitVar (.lt a b)) (aux 2 (.lt a b))
      (aux 3 (.lt a b)) (aux 4 (.lt a b))) (fill x) := by
  simp [ltGate,val,term,fillAux x _ 2 (by decide),fillAux x _ 3 (by decide),
    fillAux x _ 4 (by decide),extra,holdsR,indicator]
  by_cases h : valueR x a < valueR x b
  · have t := sub_pos.mpr h
    simp [h, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h.le),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr t).ne']
    nlinarith [Real.sq_sqrt t.le]
  · have t := sub_nonneg.mpr (not_lt.mp h)
    simp [h, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (not_lt.mp h))]
    nlinarith [Real.sq_sqrt t]

theorem fillLogic (x : ℕ → ℝ) (f : FormR) : Meets (logic f) (fill x) := by
  induction f with
  | eq a b => simp [logic,fillTree,fillEq]
  | lt a b => simp [logic,fillTree,fillLt]
  | neg a ih =>
    by_cases ha : holdsR x a <;> simp [logic,ih,negGate,val,term,indicator,holdsR,ha]
  | conj a b ih ik | disj a b ih ik =>
    by_cases ha : holdsR x a <;> by_cases hb : holdsR x b <;>
      simp [logic,ih,ik,andGate,orGate,val,term,indicator,holdsR,ha,hb]

theorem net_correct (f : FormR) : (∃ x, Meets (assertForm f) x) ↔ ∃ x, holdsR x f := by
  constructor
  · rintro ⟨x,h⟩
    rw [assertForm,meets_append] at h
    refine ⟨original x,?_⟩
    by_contra a
    simpa [integerGate,val,term,readLogic x f h.1,indicator,a] using h.2
  · rintro ⟨x,h⟩
    exact ⟨fill x,by simp [assertForm,fillLogic,integerGate,val,term,indicator,h]⟩

end StrictReal
end OpenLoop
end
