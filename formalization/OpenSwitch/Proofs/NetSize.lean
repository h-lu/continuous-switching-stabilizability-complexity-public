module

public import OpenSwitch.Proofs.EquationNet

/-!
Bound the representation size of the constraints emitted by a term or formula.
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


@[simp] theorem wt_t (t : ExprR) : weight t = (termCode t).length := rfl
@[simp] theorem wt_f (t : FormR) : weight t = (formulaCode t).length := rfl
def budget (n : ℕ) := 10000 * n ^ 2

theorem charge {u v z a b k : ℕ} (h : u ≤ budget a) (l : v ≤ budget b)
    (ht : a+b+1 ≤ k) (hz : z ≤ u+v+10000*k) : z ≤ budget k := by
  unfold budget at *
  nlinarith [Nat.mul_le_mul ht (show a+b ≤ k by omega),
    Nat.mul_le_mul_left k ht]

theorem sizeTree (t : ExprR) : weight (tree t) ≤ budget (termCode t).length := by
  induction t with
  | var i => simp [tree]
  | integer z =>
    apply charge (a:=0) (b:=0) (u:=0) (v:=0) (by simp) (by simp)
    · simp [termCode]
    simp [tree,integerGate,name,termCode,intCode,natCode,frame,Nat.size_eq_bits_len]
    omega
  | add a b h g | mul a b h g =>
    apply charge h g (by simp [termCode])
    simp [tree,addGate,mulGate,name,termCode,show Nat.size 1 = 1 by decide]
    omega

theorem sizeLogic (f : FormR) : weight (logic f) ≤ budget (formulaCode f).length := by
  induction f with
  | eq a b | lt a b =>
    apply charge (sizeTree a) (sizeTree b) (by simp [formulaCode])
    simp [logic,eqGate,ltGate,name,bitVar,aux,formulaCode,show Nat.size 1 = 1 by decide]
    omega
  | neg a h =>
    apply charge h (v:=0) (b:=0) (by simp) (by simp [formulaCode])
    simp [logic,negGate,bitVar,formulaCode,show Nat.size 1 = 1 by decide]
    omega
  | conj a b h k | disj a b h k =>
    apply charge h k (by simp [formulaCode])
    simp [logic,andGate,orGate,bitVar,formulaCode,show Nat.size 1 = 1 by decide]
    omega

theorem treeSized : Memo.Sized tree :=
  ((Small.const 10000).mul ((Small.refl _).pow 2)).mono sizeTree
theorem logicSized : Memo.Sized logic :=
  ((Small.const 10000).mul ((Small.refl _).pow 2)).mono sizeLogic

end StrictReal
end OpenLoop
end
