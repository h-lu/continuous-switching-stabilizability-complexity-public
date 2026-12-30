module

public import OpenSwitch.Proofs.EquationNet

/-!
Read values and truth indicators from a satisfying assignment to the arithmetic and logical
gates.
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


def indicator (p : Prop) : ℝ := if p then 1 else 0
def original (x : Address → ℝ) := fun i => x (name (.var i))

theorem readTree (x : Address → ℝ) (e : ExprR) :
    Meets (tree e) x → x (name e) = valueR (original x) e := by
  induction e with
  | var n => intro; rfl
  | integer z => simp [tree,integerGate,val,term,valueR]; intro h; linarith
  | add a b ih ik | mul a b ih ik =>
    simp only [tree,meets_append]
    rintro ⟨⟨u,v⟩,h⟩
    rw [valueR,← ih u,← ik v]
    simp [addGate,mulGate,val,term] at h
    linarith

theorem readEq {a b v t : ℝ} (h : a*v - b*v = 0) (j : a*t - b*t + v - 1 = 0) :
    v = indicator (a=b) := by
  unfold indicator
  split
  · subst b; linarith
  · exact (mul_eq_zero.mp (show (a-b)*v=0 by linarith)).resolve_left (sub_ne_zero.mpr ‹_›)

theorem readLt {a b v t u w : ℝ} (h : b-a-u*u+w*w=0) (k : u*w=0)
    (j : u-u*v=0) (l : u*t-v=0) : v = indicator (a<b) := by
  unfold indicator
  by_cases e : u=0
  · subst u
    rw [ite_eq_right (by nlinarith [sq_nonneg w])]
    linarith
  · have := (mul_eq_zero.mp k).resolve_left e
    subst w
    rw [ite_eq_left (by nlinarith [sq_pos_of_ne_zero e])]
    have := (mul_eq_zero.mp (show u*(1-v)=0 by linarith)).resolve_left e
    linarith

theorem readLogic (x : Address → ℝ) (f : FormR) :
    Meets (logic f) x → x (bitVar f) = indicator (holdsR (original x) f) := by
  induction f with
  | eq a b =>
    simp only [logic,meets_append]
    rintro ⟨⟨u,v⟩,h⟩
    rw [holdsR,← readTree x a u,← readTree x b v]
    simp [eqGate,val,term] at h
    exact readEq (t:=x (aux 2 (.eq a b))) (by linarith) (by linarith)
  | lt a b =>
    simp only [logic,meets_append]
    rintro ⟨⟨u,v⟩,h⟩
    rw [holdsR,← readTree x a u,← readTree x b v]
    simp [ltGate,val,term] at h
    exact readLt (t:=x (aux 2 (.lt a b))) (u:=x (aux 3 (.lt a b))) (w:=x (aux 4 (.lt a b)))
      (by linarith) (mul_eq_zero.mpr h.2.1) (by linarith) (by linarith)
  | neg a ih =>
    rintro h
    rw [logic,meets_append] at h
    have e := h.2
    simp [negGate,val,term,ih h.1] at e
    by_cases ha : holdsR (original x) a <;> simp [holdsR,indicator,ha] at * <;> linarith
  | conj a b ih ik | disj a b ih ik =>
    simp only [logic,meets_append]
    rintro ⟨⟨u,v⟩,h⟩
    simp [andGate,orGate,val,term,ih u,ik v] at h
    by_cases ha : holdsR (original x) a <;> by_cases hb : holdsR (original x) b <;>
      simp [holdsR,indicator,ha,hb] at h ⊢ <;> linarith

end StrictReal
end OpenLoop
end
