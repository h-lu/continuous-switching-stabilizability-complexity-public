module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Bits
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic

/-!
# The periodic digit graph and Appendix A

Independent statement challenge for the 34-page paper by Haibo Lu,
24 December 2026. All declarations below are open obligations or definitions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n h : ℕ}

-- block MachineSource
/-- Natural-number source problem. Program e runs on input zero. -/
def Halt (e : ℕ) : Prop := ((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom

/-- Natural index sets complete for the computably enumerable sets under total many-one maps. -/
def CompleteNat (P : ℕ → Prop) : Prop :=
  REPred P ∧ ¬ ComputablePred P ∧ ∀ Q : ℕ → Prop, REPred Q → Q ≤₀ P

-- block Counters
/-- One instruction at a fixed label. A test branches on zero, and otherwise
decrements the selected counter and follows the second label. -/
inductive CounterOp (k : ℕ) where
  | inc (which : Fin 2) (next : Fin k)
  | test (which : Fin 2) (zero nonzero : Fin k)
  | stop

/-- A finite deterministic program with an accepting stop. -/
structure Machine (k : ℕ) where
  initial : Fin k
  accept : Fin k
  code : Fin k → CounterOp k

/-- One actual counter instruction. No transition is possible from a stop. -/
def machineStep {k : ℕ} (M : Machine k) (s t : Fin k × (Fin 2 → ℕ)) : Prop :=
  match M.code s.1 with
  | .inc i j => t = (j, Function.update s.2 i (s.2 i + 1))
  | .test i u v =>
    if s.2 i = 0 then t = (u,s.2) else t = (v, Function.update s.2 i (s.2 i - 1))
  | .stop => False

/-- Reach the accepting label after finitely many steps from (ρ,0). -/
def Accepts {k : ℕ} (M : Machine k) (ρ : ℕ) : Prop :=
  ∃ y, Relation.ReflTransGen (machineStep M) (M.initial, ![ρ,0]) (M.accept,y)

/-- The allowed moves of the reversed one-integer graph in Appendix A. -/
inductive NumberOp where
  | inc
  | residue (modulus residue : ℕ)
  | twoThirds
  | threeQuarters

/-- Exact division is essential in (A.3). -/
def numberMove (a : NumberOp) (x y : ℕ) : Prop :=
  match a with
  | .inc => y = x+1
  | .residue d r => 0 < d ∧ x % d = r ∧ y = x
  | .twoThirds => 12 < x ∧ 3 ∣ x ∧ 3*y = 2*x
  | .threeQuarters => 12 < x ∧ 4 ∣ x ∧ 4*y = 3*x

/-- Finite control with a fixed finite list of directed arcs. -/
structure Program (k : ℕ) (Op : Type) where
  initial : Fin k
  terminal : Fin k
  arcs : List (Fin k × Op × Fin k)

/-- The designated terminal has no outgoing arcs. -/
def NoExit {k : ℕ} {Op : Type} (M : Program k Op) : Prop :=
  ∀ arc ∈ M.arcs, arc.1 ≠ M.terminal

/-- Finite reachability from the start, allowing guesses from the available arcs. -/
def Reaches {k : ℕ} {Op X : Type} (M : Program k Op) (step : Op → X → X → Prop)
    (x : X) (i : Fin k) (y : X) : Prop :=
  Relation.ReflTransGen (fun s t : Fin k × X =>
    ∃ a, (s.1,a,t.1) ∈ M.arcs ∧ step a s.2 t.2) (M.initial,x) (i,y)

/-- The target integer (A.4) for the encoded machine input. -/
def targetNumber (ρ : ℕ) : ℕ := 2^(14 * 2^ρ)

-- block Digits
/-- One digit instruction in (7.4). -/
structure DigitOp where
  a : Polynomial ℤ
  digit : ℤ
  b : Polynomial ℤ

/-- Fractions carry their numerator and denominator explicitly. -/
abbrev FractionZ := Polynomial ℤ × Polynomial ℤ

/-- A normalized representation of the same series. No analytic specialization is needed. -/
def EquivalentZ (s t : FractionZ) : Prop :=
  s.2.coeff 0 = 1 ∧ t.2.coeff 0 = 1 ∧ s.1 * t.2 = t.1 * s.2

/-- The initial and terminal periodic codes in (7.3). -/
def periodic (n : ℕ) : FractionZ := (Polynomial.X^(n-1), 1 - Polynomial.X^n)

/-- Apply T_a, test the constant digit, divide exactly by the indeterminate and apply
T_b. An equivalent representation of the result may be chosen after each step. -/
def digitMove (op : DigitOp) (s t : FractionZ) : Prop :=
  let Q := s.2 + op.a * s.1
  s.2.coeff 0 = 1 ∧ s.1.coeff 0 = op.digit ∧
    ∃ N : Polynomial ℤ, Polynomial.X * N = s.1 - Polynomial.C op.digit * Q ∧
      EquivalentZ (N, Q + op.b * N) t

/-- Sum of the absolute coefficients of a polynomial. -/
def weightZ (p : Polynomial ℤ) : ℕ := ∑ i ∈ p.support, (p.coeff i).natAbs

/-- The terminal index predicate, including the n ≥ 2 restriction. -/
def Terminal {k : ℕ} (M : Program k DigitOp) (n : ℕ) : Prop :=
  2 ≤ n ∧ ∃ z, Reaches M digitMove (periodic 1) M.terminal z ∧ EquivalentZ z (periodic n)

/-- All prefixes are controlled, whether or not an outgoing test can succeed.
The same integer bound applies even at intermediate vertices of incomplete scans. -/
def DigitBounds {k : ℕ} (M : Program k DigitOp) (B : ℕ) : Prop :=
  NoExit M ∧
  (∀ e ∈ M.arcs, e.2.1.a.coeff 0 = 0 ∧ e.2.1.b.coeff 0 = 0) ∧
  ∀ i z, Reaches M digitMove (periodic 1) i z →
    z.2.coeff 0 = 1 ∧ |z.1.coeff 0| ≤ 3 ∧
    (∃ s, EquivalentZ z s ∧ weightZ s.1 ≤ B ∧ weightZ s.2 ≤ B) ∧
    (i = M.terminal → ∃ n : ℕ, 2 ≤ n ∧ EquivalentZ z (periodic n))

/-- Lemma 7.2 and the input reduction in Appendix A. The two-counter machine,
the reversed integer graph and the legal prefix graph are all existential outputs.
No accepting computation is supplied as an assumption. -/
theorem digit_program :
  CompleteNat Halt ∧
    ∃ (k h l : ℕ) (M : Machine k) (I : Program h NumberOp)
      (G : Program l DigitOp) (ρ : ℕ → ℕ) (B : ℕ),
      Computable ρ ∧ Computable (fun e => targetNumber (ρ e)) ∧
      M.code M.accept = .stop ∧ CompleteNat (Accepts M) ∧
      NoExit I ∧ DigitBounds G B ∧ CompleteNat (Terminal G) ∧
      ∀ e, (Halt e ↔ Accepts M (ρ e)) ∧
        (Accepts M (ρ e) ↔ Reaches I numberMove 1 I.terminal (targetNumber (ρ e))) ∧
        (Reaches I numberMove 1 I.terminal (targetNumber (ρ e)) ↔ Terminal G (targetNumber (ρ e))) := by
  sorry

end OpenLoop
end
