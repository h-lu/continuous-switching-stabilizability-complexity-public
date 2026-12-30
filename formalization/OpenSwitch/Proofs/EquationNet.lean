module

public import OpenSwitch.Proofs.FormFold

/-!
Encode arithmetic and logical syntax by quadratic constraints on gate values and auxiliary
variables.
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


abbrev Term (α : Type) := ℤ × List α
abbrev SumR (α : Type) := List (Term α)
abbrev System (α : Type) := List (SumR α)
abbrev Address := ℕ × Bits
abbrev Net := System Address

variable {α β : Type}
def term (x : α → ℝ) (q : Term α) : ℝ := q.1 * (q.2.map x).prod
def val (P : SumR α) (x : α → ℝ) := (P.map (term x)).sum
def Meets (N : System α) (x : α → ℝ) := ∀ P ∈ N, val P x = 0
def Low (e : ℕ) (P : SumR α) := ∀ q ∈ P, q.2.length ≤ e
def Quadratic (N : System α) := ∀ P ∈ N, Low 2 P

@[simp] theorem meets_append (x : α → ℝ) (N M : System α) :
    Meets (N++M) x ↔ Meets N x ∧ Meets M x := by simp [Meets, or_imp, forall_and]
@[simp] theorem meets_cons (x : α → ℝ) (P : SumR α) (N : System α) :
    Meets (P::N) x ↔ val P x = 0 ∧ Meets N x := by simp [Meets, or_imp, forall_and]
@[simp] theorem meets_nil (x : α → ℝ) : Meets [] x := by simp [Meets]
@[simp] theorem quadratic_append (N M : System α) :
    Quadratic (N++M) ↔ Quadratic N ∧ Quadratic M := by simp [Quadratic, or_imp, forall_and]

def name (t : ExprR) : Address := (0,termCode t)
def bitVar (f : FormR) : Address := (1,formulaCode f)
def aux (k : ℕ) (f : FormR) : Address := (k,formulaCode f)

def integerGate (z : ℤ) (v : Address) : Net := [[(1,[v]),(-z,[])]]
def addGate (a b v : Address) : Net := [[(1,[v]),(-1,[a]),(-1,[b])]]
def mulGate (a b v : Address) : Net := [[(1,[v]),(-1,[a,b])]]
def negGate (a v : Address) : Net := [[(1,[v]),(1,[a]),(-1,[])]]
def andGate (a b v : Address) : Net := [[(1,[v]),(-1,[a,b])]]
def orGate (a b v : Address) : Net := [[(1,[v]),(-1,[a]),(-1,[b]),(1,[a,b])]]
def eqGate (a b v t : Address) : Net :=
  [[(1,[a,v]),(-1,[b,v])],[(1,[a,t]),(-1,[b,t]),(1,[v]),(-1,[])]]
def ltGate (a b v t u w : Address) : Net :=
  [[(1,[b]),(-1,[a]),(-1,[u,u]),(1,[w,w])],[(1,[u,w])],
    [(1,[u]),(-1,[u,v])],[(1,[u,t]),(-1,[v])]]

def tree : ExprR → Net
  | .integer z => integerGate z (name (.integer z))
  | .var _ => []
  | .add a b => tree a ++ tree b ++ addGate (name a) (name b) (name (.add a b))
  | .mul a b => tree a ++ tree b ++ mulGate (name a) (name b) (name (.mul a b))

def logic : FormR → Net
  | .eq a b => tree a ++ tree b ++ eqGate (name a) (name b) (bitVar (.eq a b)) (aux 2 (.eq a b))
  | .lt a b => tree a ++ tree b ++ ltGate (name a) (name b) (bitVar (.lt a b)) (aux 2 (.lt a b))
      (aux 3 (.lt a b)) (aux 4 (.lt a b))
  | .neg a => logic a ++ negGate (bitVar a) (bitVar (.neg a))
  | .conj a b => logic a ++ logic b ++ andGate (bitVar a) (bitVar b) (bitVar (.conj a b))
  | .disj a b => logic a ++ logic b ++ orGate (bitVar a) (bitVar b) (bitVar (.disj a b))

def assertForm (f : FormR) : Net := logic f ++ integerGate 1 (bitVar f)

theorem quadraticTree (t : ExprR) : Quadratic (tree t) := by
  induction t <;> simp [tree, *,integerGate,addGate,mulGate] <;> simp [Quadratic,Low, or_imp, forall_and]

theorem quadraticLogic (f : FormR) : Quadratic (logic f) := by
  induction f <;> simp [logic, *,quadraticTree,eqGate,ltGate,negGate,andGate,orGate] <;>
    simp [Quadratic,Low, or_imp, forall_and]

theorem quadraticAssert (f : FormR) : Quadratic (assertForm f) := by
  simp only [assertForm,quadratic_append,quadraticLogic,true_and]
  simp [integerGate,Quadratic,Low, or_imp, forall_and]

end StrictReal
end OpenLoop
end
