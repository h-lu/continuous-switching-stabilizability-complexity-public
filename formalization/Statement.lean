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
# Open-loop switching in continuous time

Common definitions for Haibo Lu, 24 December 2026. The per-result statements
declare propositions. Each Challenge embeds its own definitions so a reader
can inspect it without importing this project. All paper proofs are pending.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n h : ℕ}

-- block Matrices
/-- Real state coordinates. All numerical vector bounds use Euclidean length. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Euclidean length in coordinates, including for a row. -/
def length₂ (x : Vec d) : ℝ := Real.sqrt (∑ i, (x i)^2)

/-- Real matrices with the induced Euclidean operator norm. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Rational input matrices, before scalar extension. -/
abbrev RatMat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ

/-- A list with positions, so identical matrices can occur more than once. -/
abbrev Family (m d : ℕ) := Fin m → Mat d

/-- The input table has m matrix slots of order d. -/
abbrev Table (m d : ℕ) := Fin m → RatMat d

/-- Scalar extension of a rational matrix. -/
def realMat (A : RatMat d) : Mat d := A.map (fun x => (x : ℝ))

/-- Scalar extension of a rational list in the original order. -/
def realize (A : Table m d) : Family m d := fun i => realMat (A i)

/-- Weights on the closed simplex. Zero components are allowed. -/
def Simplex (p : Vec m) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

/-- The generator itself is averaged before the exponential is taken. -/
def mix (A : Family m d) (p : Vec m) : Mat d := ∑ i, p i • A i

/-- Convexified admissible values. -/
def InHull (A : Family m d) (B : Mat d) : Prop := ∃ p, Simplex p ∧ B = mix A p

/-- The complex spectrum of a real matrix. -/
def eig (B : Mat d) : Set ℂ := spectrum ℂ (B.map Complex.ofReal)

/-- The maximum real part of a complex eigenvalue, used in positive dimensions. -/
def abscissa (B : Mat d) : ℝ := sSup (Complex.re '' eig B)

/-- Spectral radius in positive dimension. -/
def radius (B : Mat d) : ℝ := sSup ((fun z : ℂ => ‖z‖) '' eig B)

/-- Strict stability of a constant generator. -/
def Hurwitz (B : Mat d) : Prop := ∀ z ∈ eig B, z.re < 0

/-- Existence of a Hurwitz convex combination, with a single weight vector. -/
def Static (A : Family m d) : Prop := ∃ B, InHull A B ∧ Hurwitz B

/-- The transition during one constant hold. -/
def flow (B : Mat d) (t : ℝ) : Mat d := NormedSpace.exp (t • B)

-- block Words
/-- The choice between the original finite list and its full convex hull. -/
inductive Control where
  /-- One listed mode at a time. -/
  | listed
  /-- An arbitrary instantaneous mixture. -/
  | hull

/-- Timing classes in Definition 2.1. Positivity is specified by ValidClock. -/
inductive Timing where
  /-- Lebesgue measurable switching. -/
  | free
  /-- Minimum duration of every hold, including the first one. -/
  | dwell (τ : ℝ)
  /-- Sampling step and minimum number of samples per hold. -/
  | grid (γ : ℝ) (h : ℕ)

/-- Physical timing parameters, independent of computability. -/
def ValidClock : Timing → Prop
  | .free => True
  | .dwell τ => 0 < τ
  | .grid γ h => 0 < γ ∧ 1 ≤ h

/-- Legal finite durations. No upper bound or common duration is imposed. -/
def Duration (c : Timing) (t : ℝ) : Prop :=
  0 < t ∧ match c with
    | .free => True
    | .dwell τ => τ ≤ t
    | .grid γ h => ∃ q : ℕ, h ≤ q ∧ t = q * γ

/-- Allowed coefficient at an instant. The control is a matrix, not an index. -/
def Allowed (A : Family m d) (u : Control) (B : Mat d) : Prop :=
  match u with
  | .listed => ∃ i, B = A i
  | .hull => InHull A B

/-- Chronological list of duration-generator pairs. -/
abbrev Word (d : ℕ) := List (ℝ × Mat d)

/-- Membership is checked separately for every piece, including repeated modes. -/
def Legal (A : Family m d) (u : Control) (c : Timing) (w : Word d) : Prop :=
  ∀ a ∈ w, Duration c a.1 ∧ Allowed A u a.2

/-- Length in physical time, distinct from the number of pieces. -/
def elapsed (w : Word d) : ℝ := (w.map Prod.fst).sum

/-- Later holds multiply on the left. The empty transition is the identity. -/
def endpoint (w : Word d) : Mat d := (w.reverse.map (fun a => flow a.2 a.1)).prod

-- block Dynamics
/-- A single coefficient function of time, with no state argument. -/
abbrev Signal (d : ℕ) := ℝ → Mat d

/-- On each half-open piece, play the word starting at time s. -/
def Plays (A : Signal d) (s : ℝ) (w : Word d) : Prop :=
  ∀ i : Fin w.length, ∀ r : ℝ, 0 ≤ r → r < (w.get i).1 →
    A (s + elapsed (w.take i.val) + r) = (w.get i).2

/-- Constrained signals either have a last infinite hold or a divergent sequence of cuts.
Adjacent equal values may be split, so no change of mode is forced at a cut. -/
def Concatenated (L : Family m d) (u : Control) (c : Timing) (A : Signal d) : Prop :=
  (∃ w : Word d, Legal L u c w ∧ Plays A 0 w ∧
    ∃ B, Allowed L u B ∧ ∀ t : ℝ, elapsed w ≤ t → A t = B) ∨
  (∃ a : ℕ → ℝ, a 0 = 0 ∧ Tendsto a atTop atTop ∧
    ∀ i, Duration c (a (i+1) - a i) ∧ ∀ t ∈ Ico (a i) (a (i+1)), A t = A (a i))

/-- Lebesgue measurability on the nonnegative axis, pointwise values, and any timing rule.
AEMeasurable uses the completion with respect to the restricted Lebesgue measure. -/
def Admissible (L : Family m d) (u : Control) (c : Timing) (A : Signal d) : Prop :=
  AEMeasurable A (volume.restrict (Ici 0)) ∧ (∀ t : ℝ, 0 ≤ t → Allowed L u (A t)) ∧
    (c = .free ∨ Concatenated L u c A)

/-- State equation on every compact interval starting at s, with the derivative a.e. -/
def Solves (A : Signal d) (s : ℝ) (x : ℝ → Vec d) : Prop :=
  ∀ t : ℝ, s ≤ t → AbsolutelyContinuousOnInterval x s t ∧
    ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt x ((A r).mulVec (x r)) r

/-- Nonvacuous existence of a trajectory for every state at s. -/
def HasStates (A : Signal d) (s : ℝ) : Prop :=
  ∀ v : Vec d, ∃ x, Solves A s x ∧ x s = v

/-- F s t is the transition from s to t. It must act on all solutions and all states. -/
def Fundamental (A : Signal d) (F : ℝ → ℝ → Mat d) : Prop :=
  ∀ s : ℝ, 0 ≤ s → HasStates A s ∧ F s s = 1 ∧
    ∀ t : ℝ, s ≤ t → ∀ x, Solves A s x → x t = (F s t).mulVec (x s)

/-- From time zero one fixed signal drives every trajectory to zero. -/
def Attractive (A : Signal d) : Prop :=
  HasStates A 0 ∧ ∀ x, Solves A 0 x → Tendsto x atTop (𝓝 0)

/-- Exponential decay for all initial vectors and all nonnegative real times from zero. -/
def Exponential (A : Signal d) : Prop :=
  HasStates A 0 ∧ ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ x, Solves A 0 x → ∀ t : ℝ, 0 ≤ t → length₂ (x t) ≤ C * Real.exp (-γ*t) * length₂ (x 0)

/-- A single pair of decay constants works on all observation intervals. -/
def Uniform (A : Signal d) : Prop :=
  (∀ s : ℝ, 0 ≤ s → HasStates A s) ∧ ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ s : ℝ, 0 ≤ s → ∀ x, Solves A s x → ∀ t : ℝ, s ≤ t →
      length₂ (x t) ≤ C * Real.exp (-γ*(t-s)) * length₂ (x s)

/-- The decision predicate in (1.1). Choose one signal before all initial states. -/
def Stable (L : Family m d) (u : Control) (c : Timing) : Prop :=
  ∃ A, Admissible L u c A ∧ Exponential A

/-- Repeat exactly the given word forever, beginning at zero. -/
def Repeats (w : Word d) (A : Signal d) : Prop :=
  0 < elapsed w ∧ ∀ r : ℕ, Plays A (r * elapsed w) w

/-- Actual exponential stabilization by repetition. No spectral test is assumed. -/
def GoodPeriod (L : Family m d) (u : Control) (c : Timing) (w : Word d) : Prop :=
  Legal L u c w ∧ ∃ A, Admissible L u c A ∧ Repeats w A ∧ Exponential A

/-- A period has between one and k pieces. Each convexified hold has its own weights. -/
def Pieces (L : Family m d) (u : Control) (c : Timing) (k : ℕ) : Prop :=
  ∃ w, GoodPeriod L u c w ∧ w.length ≤ k

-- block Rates
/-- Upper growth rate from the identity along a single signal, in continuous time. -/
def growth (F : ℝ → ℝ → Mat d) : ℝ :=
  limsup (fun t : ℝ => Real.log ‖F 0 t‖ / t) atTop

/-- Rates of all admissible signals, before any finite-product replacement. -/
def rates (L : Family m d) (u : Control) (c : Timing) : Set ℝ :=
  {r | ∃ A F, Admissible L u c A ∧ Fundamental A F ∧ r = growth F}

/-- The paper's λ. Nonemptiness, bounds and finite-product formula are separate goals. -/
def optimal (L : Family m d) (u : Control) (c : Timing) : ℝ := sInf (rates L u c)

-- block WordRates
/-- Finite-word log rates for a chosen size functional, restricted to positive total time. -/
def wordRates (L : Family m d) (u : Control) (c : Timing)
    (size : Mat d → ℝ) : Set ℝ :=
  {r | ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ r = Real.log (size (endpoint w)) / elapsed w}

/-- Endpoints that can be repeated and followed by an arbitrary admissible return. -/
def FiniteEndpoint (L : Family m d) (u : Control) (c : Timing) (X : Mat d) : Prop :=
  (∃ w, Legal L u c w ∧ X = endpoint w) ∨
  (c = .free ∧ ∃ A F t, Admissible L u c A ∧ Fundamental A F ∧ 0 ≤ t ∧ X = F 0 t)

-- block Encoding
/-- Input and output strings. No infinite data are in the machine alphabet. -/
abbrev Bits := List Bool

/-- Binary string languages use the usual convention of rejecting malformed strings. -/
abbrev Lang := Bits → Prop

/-- Length prefix in unary followed by a separator and the actual bits. -/
def frame (w : Bits) : Bits := List.replicate w.length true ++ [false] ++ w

/-- Natural numbers in binary, least significant bit first, with a self-delimiting length. -/
def natCode (x : ℕ) : Bits := frame x.bits

/-- One sign bit followed by the magnitude. Zero has positive sign. -/
def intCode (x : ℤ) : Bits := [decide (x < 0)] ++ natCode x.natAbs

/-- Reduced signed numerator and positive denominator. -/
def ratCode (x : ℚ) : Bits := intCode x.num ++ natCode x.den

/-- Row-major rational rectangle, with dimensions supplied by the enclosing format. -/
def rectCode (X : Matrix (Fin m) (Fin n) ℚ) : Bits :=
  (List.ofFn fun i => (List.ofFn fun j => ratCode (X i j)).flatten).flatten

/-- Binary table encoding, with list length first and dimension second. -/
def encode (L : Table m d) : Bits :=
  natCode m ++ natCode d ++ (List.ofFn fun i => rectCode (L i)).flatten

/-- A property of rational lists, with both sizes as explicit parameters. -/
abbrev Problem := ∀ m d : ℕ, Table m d → Prop

/-- Exact language of positive instances. Neither zero sizes nor trailing bits are accepted. -/
def language (P : Problem) : Lang := fun w =>
  ∃ (m d : ℕ) (L : Table m d), 0 < m ∧ 0 < d ∧ w = encode L ∧ P m d L

/-- Syntactically valid tables for the specified shape or structural restriction. -/
def domain (D : Problem) : Lang := language D

/-- Positive cases within a restriction. -/
def restricted (D P : Problem) : Lang := language fun m d A => D m d A ∧ P m d A

/-- Both sizes are fixed, while all rational entries remain inputs. -/
def shape (m₀ d₀ : ℕ) : Problem := fun m d _ => m = m₀ ∧ d = d₀

/-- Finite data map computable on all natural-number arguments. -/
def EffectiveTable (T : ℕ → Table m d) : Prop := Computable fun e => encode (T e)

/-- A uniformly computable rational sequence in reduced form. -/
def EffectiveRat (v : ℕ → ℚ) : Prop := Computable fun e => ratCode (v e)

/-- A fast name for a real constant. Every accuracy index has a rational approximation. -/
def EffectiveReal (x : ℝ) : Prop :=
  ∃ a : ℕ → ℚ, EffectiveRat a ∧ ∀ n, |(a n : ℝ) - x| ≤ (1 / 2 : ℝ)^n

-- block Decisions
/-- Computability is required for the clock in enumeration and completeness results. -/
def EffectiveClock : Timing → Prop
  | .free => True
  | .dwell τ => EffectiveReal τ
  | .grid γ _ => EffectiveReal γ

/-- The unrestricted decision problem for a selected control set and clock. -/
def switching (u : Control) (c : Timing) : Problem :=
  fun _ _ L => Stable (realize L) u c

/-- The bounded-piece decision problem. The bound is external to the input table. -/
def bounded (u : Control) (c : Timing) (k : ℕ) : Problem :=
  fun _ _ L => Pieces (realize L) u c k

/-- Constant convex combination on rational data. -/
def constantProblem : Problem := fun _ _ L => Static (realize L)

-- block Shift
/-- Shift every listed generator by the same scalar. -/
def shifted (q : ℚ) (L : Table m d) : Table m d := fun i => L i - q • (1 : RatMat d)

-- block MachineSource
/-- Natural-number source problem. Program e runs on input zero. -/
def Halt (e : ℕ) : Prop := ((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom

/-- Natural index sets complete for the computably enumerable sets under total many-one maps. -/
def CompleteNat (P : ℕ → Prop) : Prop :=
  REPred P ∧ ¬ ComputablePred P ∧ ∀ Q : ℕ → Prop, REPred Q → Q ≤₀ P

-- block Recursion
/-- Completeness of a binary language. Even negative inputs must map to legal instances. -/
def SigmaComplete (D P : Lang) : Prop :=
  (∀ b, P b → D b) ∧ REPred P ∧ ¬ ComputablePred P ∧
    ∀ Q : ℕ → Prop, REPred Q → ∃ f : ℕ → Bits, Computable f ∧
      ∀ e, D (f e) ∧ (Q e ↔ P (f e))

/-- Completeness for the decision problem restricted to a fixed shape. -/
def FixedComplete (m d : ℕ) (P : Problem) : Prop :=
  SigmaComplete (domain (shape m d)) (restricted (shape m d) P)

/-- A partial recursive Boolean test must terminate with the specified answer on the promise.
It can behave arbitrarily, including diverging, on all other strings. -/
def PromiseTest (yes no : Lang) : Prop :=
  ∃ test : Bits →. Bool, Partrec test ∧
    (∀ b, yes b → true ∈ test b) ∧ (∀ b, no b → false ∈ test b)

-- block Search
/-- Countable durations for a strict search. Dwell certificates use strict slack.
On a grid the actual real multiple is used, even when it is irrational. -/
def SearchTime (c : Timing) (t : ℝ) : Prop :=
  match c with
  | .free => ∃ q : ℚ, 0 < q ∧ t = q
  | .dwell τ => ∃ q : ℚ, τ < q ∧ t = q
  | .grid γ h => ∃ r : ℕ, h ≤ r ∧ t = r * γ

/-- One certificate. A power is used only in the norm test, never in the piece count. -/
def Certificate (L : Table m d) (u : Control) (c : Timing) (w : Word d) : Prop :=
  Legal (realize L) u c w ∧ 0 < elapsed w ∧
    (∀ a ∈ w, SearchTime c a.1 ∧ (u = .hull →
      ∃ p : Fin m → ℚ, Simplex (fun i => p i) ∧ a.2 = mix (realize L) (fun i => p i))) ∧
    ∃ q : ℕ, 0 < q ∧ ‖(endpoint w) ^ q‖ < 1

-- block PolynomialTime
/-- A total bit-string transformation in polynomial time on a single finite stack machine.
All stack alphabets must be finite, including the work stacks. Time is in input bits. -/
def Poly (f : Bits → Bits) : Prop :=
  ∃ h : Turing.TM2ComputableInPolyTime (id : Bits → Bits) id f,
    ∀ i, Finite (h.tm.Γ i)

/-- Deterministic polynomial time, with a single Boolean answer bit. -/
def InP (L : Lang) : Prop :=
  ∃ f : Bits → Bool, Poly (fun w => [f w]) ∧ ∀ w, L w ↔ f w = true

/-- Polynomially bounded binary certificates checked by one deterministic verifier. -/
def InNP (L : Lang) : Prop :=
  ∃ (bound : Polynomial ℕ) (v : Bits → Bool), Poly (fun w => [v w]) ∧
    ∀ w, L w ↔ ∃ y : Bits, y.length ≤ bound.eval w.length ∧ v (frame w ++ y) = true

/-- Total polynomial-time many-one reduction into the specified legal output domain. -/
def Karp (L D P : Lang) : Prop :=
  ∃ f, Poly f ∧ ∀ b, D (f b) ∧ (L b ↔ P (f b))

/-- NP membership and Karp hardness for every language in NP. -/
def NPComplete (D P : Lang) : Prop :=
  (∀ b, P b → D b) ∧ InNP P ∧ ∀ L, InNP L → Karp L D P

-- block RealTheory
/-- Terms of the ordered ring language with binary integer constants. -/
inductive ExprR where
  | integer (z : ℤ)
  | var (i : ℕ)
  | add (a b : ExprR)
  | mul (a b : ExprR)

/-- Quantifier-free formulas. All occurring variables are existentially closed below. -/
inductive FormR where
  | eq (a b : ExprR)
  | lt (a b : ExprR)
  | neg (a : FormR)
  | conj (a b : FormR)
  | disj (a b : FormR)

/-- Prefix serialization. Each term opcode has two bits. -/
def termCode : ExprR → Bits
  | .integer z => [false,false] ++ intCode z
  | .var i => [false,true] ++ natCode i
  | .add a b => [true,false] ++ termCode a ++ termCode b
  | .mul a b => [true,true] ++ termCode a ++ termCode b

/-- Prefix serialization of the five formula constructors, with fixed three-bit opcodes. -/
def formulaCode : FormR → Bits
  | .eq a b => [false,false,false] ++ termCode a ++ termCode b
  | .lt a b => [false,false,true] ++ termCode a ++ termCode b
  | .neg a => [false,true,false] ++ formulaCode a
  | .conj a b => [false,true,true] ++ formulaCode a ++ formulaCode b
  | .disj a b => [true,false,false] ++ formulaCode a ++ formulaCode b

/-- Real evaluation of a ring term. -/
def valueR (x : ℕ → ℝ) : ExprR → ℝ
  | .integer z => z
  | .var i => x i
  | .add a b => valueR x a + valueR x b
  | .mul a b => valueR x a * valueR x b

/-- Ordinary Boolean semantics over the ordered field of real numbers. -/
def holdsR (x : ℕ → ℝ) : FormR → Prop
  | .eq a b => valueR x a = valueR x b
  | .lt a b => valueR x a < valueR x b
  | .neg a => ¬ holdsR x a
  | .conj a b => holdsR x a ∧ holdsR x b
  | .disj a b => holdsR x a ∨ holdsR x b

/-- A whole, well-formed existential real sentence in the chosen grammar. -/
def Sentence : Lang := fun b => ∃ f, b = formulaCode f

/-- The existential theory of the reals. A finite term tree reads only finitely many indices. -/
def ETR : Lang := fun b => ∃ f, b = formulaCode f ∧ ∃ x, holdsR x f

/-- Membership and hardness for ∃ℝ, including a direct reduction of ETR. -/
def ERComplete (D P : Lang) : Prop :=
  (∀ b, P b → D b) ∧ Karp P Sentence ETR ∧ Karp ETR D P ∧
    ∀ L, Karp L Sentence ETR → Karp L D P

-- block Linear
/-- Attach a final column, final row and corner, in that order. -/
def border {K : Type} (B : Matrix (Fin n) (Fin n) K) (v f : Fin n → K) (r : K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of fun i j =>
  if hi : i.val < n then
    if hj : j.val < n then B ⟨i.val,hi⟩ ⟨j.val,hj⟩ else v ⟨i.val,hi⟩
  else if hj : j.val < n then f ⟨j.val,hj⟩ else r

/-- Coordinate vector at i. -/
def unit {K : Type} [Zero K] [One K] (i : Fin n) : Fin n → K :=
  fun j => if i = j then 1 else 0

/-- Entrywise symmetry, with no sign or definiteness condition. -/
def Symmetric {K : Type} (M : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, M i j = M j i

/-- Arrow matrix (3.1), with the parameter row at the bottom. -/
def arrow {K : Type} [Field K] (M : Matrix (Fin n) (Fin n) K)
    (a b : K) (p : Fin n → K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  border ((-a) • (1 : Matrix (Fin n) (Fin n) K)) (M.mulVec p) p (-b)

/-- The real list of arrow generators at the simplex vertices. -/
def arrows (M : Mat n) (a b : ℝ) : Family n (n+1) := fun i => arrow M a b (unit i)

/-- The quadratic objective on weights. -/
def quad (M : Mat n) (p : Vec n) : ℝ := ∑ i, p i * M.mulVec p i

/-- Quadratic minimum over the simplex of the full list. -/
def minimumQ (M : Mat n) : ℝ := sInf {v | ∃ p, Simplex p ∧ v = quad M p}

/-- Minimizers need not be unique. -/
def Minimizer (M : Mat n) (p : Vec n) : Prop := Simplex p ∧ quad M p = minimumQ M

/-- Larger root of the quadratic factor in (3.2) when h is nonnegative. -/
def root (a b h : ℝ) : ℝ := (-a - b + Real.sqrt ((a-b)^2 + 4*h)) / 2

/-- Compare the last coordinates from the last basis vector, at every nonnegative time. -/
def Compares (A : Signal (n+1)) (B : Mat (n+1)) : Prop :=
  HasStates A 0 ∧ ∀ x, Solves A 0 x → x 0 = unit (Fin.last n) →
    ∀ t : ℝ, 0 ≤ t →
      let y := flow B t (Fin.last n) (Fin.last n)
      0 < y ∧ y ≤ x t (Fin.last n)

/-- Attainment in the hull by the actual constant signal with the claimed rate. -/
def AttainedBy (L : Family m d) (B : Mat d) (r : ℝ) : Prop :=
  Admissible L .hull .free (fun _ => B) ∧
    ∃ F, Fundamental (fun _ => B) F ∧ growth F = r ∧ r = optimal L .hull .free

-- block Graphs
/-- Ordered adjacency bits. Simplicity is imposed separately. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

/-- The paper's simple undirected input graph. -/
def Simple (G : Graph n) : Prop :=
  (∀ i, G i i = false) ∧ ∀ i j, G i j = G j i

/-- An independent vertex set, including the possibility of a singleton. -/
def Independent (G : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G i j = false

/-- Maximum independent-set cardinality, over the entire finite graph. -/
def alpha (G : Graph n) : ℕ :=
  (Finset.univ.filter (Independent G)).sup Finset.card

/-- The matrix I + C in (1.2). -/
def graphM (G : Graph n) : RatMat n :=
  Matrix.of fun i j => if i = j ∨ G i j = true then 1 else 0

/-- Rational b at the indicated target size, used only for j at least two. -/
def graphB (j : ℕ) : ℚ := 1 / ((j : ℚ) - 1)

/-- Vlassis–Jungers ordered rational matrix list. -/
def graphTable (G : Graph n) (j : ℕ) : Table n (n+1) :=
  fun i => arrow (graphM G) 1 (graphB j) (unit i)

/-- The closed form in Theorem A. -/
def graphRate (G : Graph n) (j : ℕ) : ℝ := root 1 (graphB j) (1 / (alpha G : ℝ))

/-- Equal mass on S and zero elsewhere. -/
def massOn (S : Finset (Fin n)) : Vec n :=
  fun i => if i ∈ S then 1 / (S.card : ℝ) else 0

/-- The short listed period in Corollary 3.3, in the supplied order. -/
def graphPeriod (G : Graph n) (j : ℕ) (w : List (Fin n)) : Word (n+1) :=
  w.map fun i => (1 / (16 * (j : ℝ)^2 * ((j : ℝ)-1)), realize (graphTable G j) i)

-- block GraphCodes
/-- Graph input with n, j and all n² adjacency bits in row-major order. -/
def graphCode (G : Graph n) (j : ℕ) : Bits :=
  natCode n ++ natCode j ++ (List.ofFn fun i => List.ofFn (G i)).flatten

/-- Polynomial equivalence of the graph and table encodings on all graph instances. -/
def GraphConversion : Prop :=
  ∃ f g, Poly f ∧ Poly g ∧ ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n →
    f (graphCode G j) = encode (graphTable G j) ∧
    g (encode (graphTable G j)) = graphCode G j

/-- The graph family as an actual language of binary tables, optionally testing P. -/
def onGraphs (P : Problem) : Lang := fun b =>
  ∃ (n j : ℕ) (G : Graph n), Simple G ∧ 2 ≤ j ∧ j ≤ n ∧
    b = encode (graphTable G j) ∧ P n (n+1) (graphTable G j)

/-- All rational symmetric arrow instances with a ≥ b > 0, with test P on their lists. -/
def onArrows (P : Problem) : Lang := fun w =>
  ∃ (n : ℕ) (M : RatMat n) (a b : ℚ), 0 < n ∧ Symmetric M ∧ b ≤ a ∧ 0 < b ∧
    let L : Table n (n+1) := fun i => arrow M a b (unit i)
    w = encode L ∧ P n (n+1) L

-- block Plane
/-- Angular velocity on unit vectors, extended homogeneously to all planar vectors. -/
def angular (A : Mat 2) (x : Vec 2) : ℝ :=
  x 0 * A.mulVec x 1 - x 1 * A.mulVec x 0

/-- Condition (6.1). One orientation is fixed. The mode can depend on the line. -/
def CanTurn (L : Family m 2) : Prop :=
  ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧
    ∀ x : Vec 2, x ≠ 0 → ∃ i, 0 < σ * angular (L i) x

/-- Candidate rates on the two branches of Proposition 6.1. -/
def planarCandidates (L : Family m 2) : Set ℝ :=
  if CanTurn L then {r | ∃ i, r = (L i).trace / 2}
  else {r | ∃ i j, ∃ p ∈ Icc (0 : ℝ) 1, r = abscissa ((1-p) • L i + p • L j)}

-- block Positive
/-- Metzler matrices may have zero off-diagonal entries. -/
def Metzler (B : Mat d) : Prop := ∀ i j, i ≠ j → 0 ≤ B i j

/-- Every off-diagonal entry is strictly positive. -/
def StrictMetzler (B : Mat d) : Prop := ∀ i j, i ≠ j → 0 < B i j

-- block MetzlerInput
/-- The hardness subclass in Proposition 4.1, on the actual list. -/
def MetzlerMinusOne : Problem := fun _ _ L =>
  ∀ i, Metzler (realize L i) ∧ ∀ j, L i j j = -1

-- block Critical
/-- Every generator in this family has the individual spectral and positivity properties in B and C. -/
def CriticalMetzler (L : Family m d) : Prop :=
  ∀ i, StrictMetzler (L i) ∧ abscissa (L i) = 0

-- block Append
/-- Append the return at the last index, preserving all earlier indices. -/
def appendMode {K : Type} (L : Fin m → K) (R : K) : Fin (m+1) → K :=
  Fin.lastCases (motive := fun _ => K) R L

/-- Outer product of the column u and row f. -/
def outer {K : Type} [Mul K] (u f : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => u i * f j

-- block Gain
/-- Bilinear evaluation of a real transition between the specified row and column. -/
def gain (f : Vec d) (X : Mat d) (u : Vec d) : ℝ := ∑ i, f i * X.mulVec u i

-- block Return
/-- Generator b(uf-I) in (5.1), with normalization and positivity stated in the goals. -/
def back (b : ℝ) (u f : Vec d) : Mat d := b • (outer u f - 1)

/-- Rescale every duration without changing the order or generator choices. -/
def dilate (θ : ℝ) (w : Word d) : Word d := w.map fun a => (θ*a.1, a.2)

-- block Commute
/-- Pairwise commutation of the non-return generators. -/
def Commuting (D : Family m d) : Prop := ∀ i j, D i * D j = D j * D i

-- block Two
/-- Two physical holds with freely chosen convexified first generator and a pure return.
A prescribed lower bound applies to both durations, even for a very large dwell. -/
def TwoHolds (D : Family m d) (C : Mat d) (c : Timing) : Prop :=
  ∃ (p : Vec m) (s t : ℝ), Simplex p ∧
    GoodPeriod (appendMode D C) .hull c [(s,mix D p),(t,C)]

/-- The clocks for the two-piece construction are free time and minimum dwell only. -/
def ContinuousClock : Timing → Prop
  | .free => True
  | .dwell _ => True
  | .grid _ _ => False

-- block TwoMap
/-- Fixed rational input, apart from the return. The same map must work for every bound k.
The listed free problem is compared without a two-piece bound. -/
def TwoReduction (D : Table m d) (C : ℕ → RatMat d) : Prop :=
  Commuting (realize D) ∧ EffectiveTable (fun e => appendMode D (C e)) ∧
  ∀ e,
    let L := realize (appendMode D (C e))
    CriticalMetzler L ∧
      (∀ u, Halt e ↔ Stable L u .free) ∧
      ∀ c, ValidClock c → ContinuousClock c →
        (Halt e → TwoHolds (realize D) (realMat (C e)) c) ∧
        ∀ k : ℕ, 2 ≤ k → (Halt e ↔ Pieces L .hull c k)

-- block Cone
/-- A proper cone is closed, convex, pointed, nonempty in its interior, and closed under
nonnegative scaling. The topology of the coordinate space is the usual finite-dimensional one. -/
def ProperCone (K : Set (Vec d)) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (∀ x ∈ K, ∀ a : ℝ, 0 ≤ a → a • x ∈ K) ∧
    (∀ x ∈ K, -x ∈ K → x = 0) ∧ (interior K).Nonempty

-- block Preservation
/-- Invariance under every positive real duration of each listed generator. -/
def Preserves (L : Family m d) (K : Set (Vec d)) : Prop :=
  ∀ i t, 0 < t → ∀ x ∈ K, (flow (L i) t).mulVec x ∈ K

-- block Lorentz
/-- The Lorentz cone of triples (half trace, spatial coordinates) in (8.1). -/
def Lorentz (X : Vec 3) : Prop := Real.sqrt (X 1 ^ 2 + X 2 ^ 2) ≤ X 0

/-- A rational linear embedding used at one polygon vertex. -/
abbrev Embed := Matrix (Fin 5) (Fin 3) ℚ

/-- The explicit Minkowski sum of the rational images of the cone, not an oracle for K. -/
def polygonCone (U : Fin n → Embed) : Set (Vec 5) :=
  {x | ∃ X : Fin n → Vec 3, (∀ i, Lorentz (X i)) ∧
    x = ∑ i, ((U i).map (fun a => (a : ℝ))).mulVec (X i)}

-- block Witness
/-- The single unit vector test (9.10), with all finite listed words of arbitrary lengths. -/
def ConeWitness (L : Family m d) : Prop :=
  ∃ p : Vec d, length₂ p = 1 ∧
    ∀ w, Legal L .listed .free w → 1 ≤ gain p (endpoint w) p

/-- Adjoining one symmetric return may force the infimum to be exactly zero. -/
def SymmetricExtension (L : Family m d) (u : Control) : Prop :=
  ∃ p : Vec d, length₂ p = 1 ∧ optimal (appendMode L (outer p p - 1)) u .free = 0

-- block Lie
/-- Remove the scalar part from a real matrix. -/
def traceless (A : Mat d) : Mat d := A - (A.trace / (d : ℝ)) • (1 : Mat d)

/-- Membership in the real Lie algebra generated by the traceless parts, via its universal property. -/
def Generated (L : Family m d) (X : Mat d) : Prop :=
  ∀ S : Submodule ℝ (Mat d), (∀ i, traceless (L i) ∈ S) →
    (∀ A ∈ S, ∀ B ∈ S, A*B - B*A ∈ S) → X ∈ S

/-- Equality with all traceless matrices, not just absence of a common invariant line. -/
def FullLie (L : Family m d) : Prop := ∀ X, Generated L X ↔ X.trace = 0

/-- No common nonzero proper real invariant subspace. -/
def Irreducible (L : Family m d) : Prop :=
  ∀ S : Submodule ℝ (Vec d), (∀ i, ∀ x ∈ S, (L i).mulVec x ∈ S) → S = ⊥ ∨ S = ⊤

/-- Diagonalizable over the reals with all eigenvalues integral, repetitions allowed. -/
def IntegralDiagonal (A : Mat d) : Prop :=
  ∃ (S : Mat d) (z : Fin d → ℤ), S.det ≠ 0 ∧
    A*S = S * Matrix.diagonal (fun i => (z i : ℝ))

-- block Projection
/-- Orthogonality is not required of a projection. -/
def Projection (r : ℕ) (P : RatMat d) : Prop := P*P = P ∧ P.rank = r

-- block Low
/-- One fixed image line and a matrix polynomial of degree at most two in a bounded
computable rational parameter. The other projections are constant. -/
def VaryingReturn (R : ℕ → RatMat 5) : Prop :=
  ∃ (q : ℕ → ℚ) (B : ℚ) (X Y Z : RatMat 5) (z : Fin 5 → ℚ),
    EffectiveRat q ∧ 0 < B ∧ z ≠ 0 ∧ ∀ e,
      |q e| ≤ B ∧ R e = X + q e • Y + (q e)^2 • Z ∧ Projection 1 (R e) ∧
        Set.range (R e).mulVec = Set.range (fun t : ℚ => t • z)

-- block Five
/-- Five-dimensional rational generators P-I, with a single varying return in the last slot. -/
def fiveTable (P : Table m 5) (R : RatMat 5) : Table (m+1) 5 :=
  fun i => appendMode P R i - 1

-- block LowMap
/-- Positive and negative cases of the same reduction for all physical timing parameters.
Arbitrarily long real dwell and all sampling grids are included before asking about algorithms. -/
def LowReduction (T : ℕ → Table m d) : Prop :=
  EffectiveTable T ∧ ∀ e,
    let L := realize (T e)
    FullLie L ∧ Irreducible L ∧ ¬ Static L ∧
      ∀ c, ValidClock c →
        (Halt e → ∃ w, GoodPeriod L .listed c w) ∧
        ∀ u, (Halt e ↔ Stable L u c) ∧ (¬ Halt e → optimal L u c = 0)

/-- The explicit cone, fixed for the entire five-dimensional reduction. -/
def CommonPolygon (T : ℕ → Table m 5) (U : Fin n → Embed) : Prop :=
  ProperCone (polygonCone U) ∧ (∀ i, (U i).rank = 3) ∧
    ∀ e, Preserves (realize (T e)) (polygonCone U)

/-- All generators in the six-dimensional construction are strictly Metzler in physical
coordinates, with individual spectral abscissa zero and integral spectra. -/
def SixStructure (T : ℕ → Table m 6) : Prop :=
  ∀ e, CriticalMetzler (realize (T e)) ∧ ∀ i, IntegralDiagonal (realize (T e) i)

/-- Complexity for both control alphabets under every fixed effective timing rule. -/
def AllClocksComplete (m d : ℕ) : Prop :=
  ∀ c, ValidClock c → EffectiveClock c → ∀ u,
    FixedComplete m d (switching u c) ∧
    SigmaComplete (domain (fun _ _ _ => True)) (language (switching u c))

-- block RationalWords
/-- A rational column or row. -/
abbrev QVec (d : ℕ) := Fin d → ℚ

/-- Rational vector in real coordinates. -/
def asReal (x : QVec d) : Vec d := fun i => x i

/-- A vector is coded by its entries. The dimension is fixed by the target. -/
def vectorCode (v : QVec d) : Bits := (List.ofFn fun i => ratCode (v i)).flatten

/-- One total algorithm producing the entries for all inputs. -/
def EffectiveVector (v : ℕ → QVec d) : Prop := Computable fun e => vectorCode (v e)

/-- Discrete words are read in chronological order. Later factors act on the left. -/
def discrete (A : Table m d) (w : List (Fin m)) : RatMat d := (w.reverse.map A).prod

/-- Rational scalar evaluation, including the empty word. -/
def pairQ (f v : QVec d) : ℚ := ∑ i, f i * v i

-- block Gap
/-- Theorem 9.3 excludes the listed grid. All other timing and control pairs are covered. -/
def GapClass (u : Control) (c : Timing) : Prop :=
  ValidClock c ∧ match c with
    | .grid _ _ => u = .hull
    | _ => True

/-- The two promised sides on rational lists of order five with integral diagonalizations. -/
def gapSide (m : ℕ) (u : Control) (c : Timing) (test : ℝ → Prop) : Lang := fun w =>
  ∃ L : Table m 5, w = encode L ∧ (∀ i, IntegralDiagonal (realize L i)) ∧
    test (optimal (realize L) u c)

/-- A single effective map independent of dwell, sampling, and control class.
No single-varying-mode or cone restriction is imposed here. -/
def GapReduction (T : ℕ → Table m 5) : Prop :=
  EffectiveTable T ∧ ∀ e,
    let L := realize (T e)
    (∀ i, IntegralDiagonal (L i)) ∧ FullLie L ∧ Irreducible L ∧
      ∀ u c, GapClass u c →
        (Halt e → optimal L u c ≤ -1) ∧ (¬ Halt e → optimal L u c = 1)

-- block GapList
/-- The unshifted list in the proof of Theorem 9.3. -/
def beforeGap (P : Table m 5) (a g : QVec 5) : Table (m+1) 5 :=
  appendMode (fun i => P i - 1) ((4 : ℚ) • (outer a g - 1))

-- block GapZero
/-- Finite interpolation with the physical timing rule enforced on every hold.
The grid witness may contain the return as a component of a convex combination. -/
def FiniteZero (P : Table m 5) (a g : QVec 5) (u : Control) (c : Timing) : Prop :=
  let L := realize (beforeGap P a g)
  ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ gain (asReal g) (endpoint w) (asReal a) = 0

-- block ConeProblem
/-- Table followed by the number of embeddings and their rational entries. -/
def withCone (L : Table m 5) (U : Fin n → Embed) : Bits :=
  encode L ++ natCode n ++ (List.ofFn fun i => rectCode (U i)).flatten

/-- A promise domain with an explicit invariant cone. Testing either truth value
uses the same representation, with or without the certificate being supplied. -/
def coneSide (m : ℕ) (supplied : Bool) (answer : Prop → Prop) : Lang := fun b =>
  ∃ (L : Table m 5) (n : ℕ) (U : Fin n → Embed),
    b = (if supplied then withCone L U else encode L) ∧
    ProperCone (polygonCone U) ∧ Preserves (realize L) (polygonCone U) ∧
    answer (ConeWitness (realize L))

/-- The full promise without a supplied polygon description. -/
def properSide (m : ℕ) (answer : Prop → Prop) : Lang := fun b =>
  ∃ L : Table m 5, b = encode L ∧
    (∃ K, ProperCone K ∧ Preserves (realize L) K) ∧ answer (ConeWitness (realize L))

-- block Rounding
/-- Evaluate an integer polynomial over the reals. -/
def evalZ {q : ℕ} (F : MvPolynomial (Fin q) ℤ) (x : Vec q) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) x F

/-- A *single* parameter polynomial, whose homogenizations in the unknowns all
have one fixed degree ν. The distinguished coordinate is the first one. -/
def HomogeneousFamily {q : ℕ} (ν : ℕ) (P : MvPolynomial (Fin (q+1)) ℤ)
    (F : ℕ → MvPolynomial (Fin (q+1)) ℤ) : Prop :=
  1 ≤ ν ∧ ∀ e,
    (∀ α ∈ (F e).support, (∑ i, α i) = ν) ∧
    ∀ x : Vec q, evalZ (F e) (Fin.cons 1 x) = evalZ P (Fin.cons (e : ℝ) x)

/-- Positive integer unknowns in (5.5). The parameter may be zero. -/
def IntegerRoot {q : ℕ} (P : MvPolynomial (Fin (q+1)) ℤ) (e : ℕ) : Prop :=
  ∃ n : Fin q → ℕ, (∀ i, 1 ≤ n i) ∧
    MvPolynomial.eval (Fin.cons (e : ℤ) (fun i => (n i : ℤ))) P = 0

/-- The weighted strict test H_e in (5.6). The variable y is stored at index zero of y. -/
def residual {q : ℕ} (ν : ℕ) (F : MvPolynomial (Fin (q+1)) ℤ)
    (x y : Vec (q+1)) : ℝ :=
  let B := 1 + ∑ i, x i
  let L := 1 + (ν : ℝ) * 2^ν * ∑ α ∈ F.support, |(F.coeff α : ℝ)|
  (100 * L * B^(ν+1))^2 *
    ((∑ i, Real.sin (x i)^2) + ((x 0 - 3)*(4 - x 0) - y 0)^2 + evalZ F x ^ 2 +
      ∑ i : Fin q, (x i.succ - 1 - y i.succ)^2)

/-- The quantitative rounding conclusion is required for every point below one.
It supplies actual positive integers and the distinguished first coordinate. -/
def Rounded {q : ℕ} (P : MvPolynomial (Fin (q+1)) ℤ) (e : ℕ) (x : Vec (q+1)) : Prop :=
  ∃ n : Fin q → ℕ, (∀ i, 1 ≤ n i) ∧
    MvPolynomial.eval (Fin.cons (e : ℤ) (fun i => (n i : ℤ))) P = 0 ∧
    |x 0 - Real.pi| ≤ Real.pi/2 ∧
    ∀ i : Fin q, |x i.succ - Real.pi * n i| ≤ Real.pi/2

/-- Fixed commuting rational generators realize s(H_e - 1), with a computable
rational row as the only input-dependent coefficient. -/
def CoefficientFamily {q : ℕ} (ν : ℕ) (F : ℕ → MvPolynomial (Fin (q+1)) ℤ) : Prop :=
  ∃ (r : ℕ) (L : Table ((q+1)+(q+1)+1) r) (v : QVec r) (f : ℕ → QVec r),
    0 < r ∧ EffectiveVector f ∧ Commuting (realize L) ∧
    (∀ i, ∀ z ∈ eig (realize L i), z.re = 0) ∧
    ∀ e, pairQ (f e) v = 0 ∧ ∀ (s : ℝ) (x y : Vec (q+1)),
      0 ≤ s → (∀ i, 0 ≤ x i ∧ 0 ≤ y i) →
        let t := Fin.cons s (Fin.append x y)
        gain (asReal (f e)) (NormedSpace.exp (mix (realize L) t)) (asReal v) =
          s * (residual ν (F e) x y - 1)

-- block Lift
/-- Coordinates for (5.3). The extra coordinate is first. -/
def auxiliary {K : Type} [Field K] (a : K) (A : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin (d+1)) (Fin (d+1)) K :=
  Matrix.of fun i j => Fin.cases 0 (fun k =>
    Fin.cases 0 (fun l => (A - a • (1 : Matrix (Fin d) (Fin d) K)) k l) j) i

/-- Either the lifted column or the lifted row, before changing coordinates. -/
def liftedVector (η : ℚ) (x : QVec d) : QVec (d+1) := Fin.cons 1 (η • x)

/-- The columns are the all-ones column followed by e_i - e_last. -/
def basisChange (d : ℕ) : RatMat (d+1) :=
  Matrix.of fun i j => Fin.cases 1 (fun k : Fin d =>
    (if i = k.castSucc then 1 else 0) - (if i = Fin.last d then 1 else 0)) j

/-- Similarity to physical coordinates. -/
def physical (B : RatMat (d+1)) : RatMat (d+1) :=
  basisChange d * B * (basisChange d)⁻¹

/-- The physical list including the return at rate one. -/
def liftTable (L : Table m d) (a : ℕ) (η : ℚ) (v f : QVec d) : Table (m+1) (d+1) :=
  appendMode (fun i => physical (auxiliary (a : ℚ) (L i)))
    (physical (outer (liftedVector η v) (liftedVector η f) - 1))

/-- Lift every hold, preserving its duration. -/
def liftWord (a : ℕ) (w : Word d) : Word (d+1) :=
  w.map fun p => (p.1, auxiliary (a : ℝ) p.2)

/-- Simultaneous positivity and the gain identity (5.4) for arbitrary words. -/
def PositiveLift (L : Table m d) (a : ℕ) (η : ℚ) (v f : QVec d) : Prop :=
  let S := basisChange d
  let u := liftedVector η v
  let g := liftedVector η f
  S.det ≠ 0 ∧ (∀ j, 0 < S.mulVec u j ∧ 0 < Matrix.vecMul g S⁻¹ j) ∧
  (∀ i, StrictMetzler (realize (liftTable L a η v f) i)) ∧
  ∀ w, Legal (realize L) .listed .free w →
    let h := gain (asReal g) (endpoint (liftWord a w)) (asReal u)
    0 < h ∧ h = 1 + (η : ℝ)^2 * Real.exp (-(a : ℝ)*elapsed w) *
      gain (asReal f) (endpoint w) (asReal v)

/-- The two physical generators in Example 5.3. -/
def sinePair : Family 2 3 :=
  ![(1/3 : ℝ) • !![-7,2,5;6,-9,3;1,7,-8], (1/16 : ℝ) • !![-11,10,5;4,-8,4;3,6,-13]]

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

-- block Letters
/-- The common planar start column (0,1). -/
def startLine : QVec 2 := ![0,1]

/-- Affine letter with upper right entry c. -/
def affineLetter (D c : ℚ) : RatMat 2 := !![1,c;0,D]

/-- Distinct eigenvalues 1 and D by the characteristic polynomial of order two. -/
def PlanarSpectrum (M : RatMat 2) (D : ℚ) : Prop := M.trace = 1+D ∧ M.det = D

/-- The exterior is a one-sided cone in the whole real plane. -/
def Exterior (R : ℚ) (x : Vec 2) : Prop := (R : ℝ) * |x 1| ≤ x 0

/-- All the letters of Lemma 7.1, with the two required special matrices. -/
def LetterList (D R : ℚ) (A : Table m 2) : Prop :=
  0 < D ∧ D < 1 ∧ 2 < R ∧
  (∃ i, A i = affineLetter D 0) ∧ (∃ i, A i = affineLetter D (2*(1-D))) ∧
  ∀ i, PlanarSpectrum (A i) D ∧
    ∀ x, Exterior R x → Exterior R ((realize A i).mulVec x)

/-- Every unconstrained planar product is available, including the empty word. -/
def HitsRow (A : Table m 2) (f : QVec 2) : Prop :=
  ∃ w, pairQ f ((discrete A w).mulVec startLine) = 0

/-- Equality test, a bounded computable row and the uniform height estimate (7.2). -/
def EqualityLetters (D R : ℚ) (A : Table m 2) (f : ℕ → QVec 2) (B : ℕ) : Prop :=
  LetterList D R A ∧ 1 < B ∧ EffectiveVector f ∧
    CompleteNat (fun n => 2 ≤ n ∧ HitsRow A (f n)) ∧
    ∃ K : ℚ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      (f n) 1 = 1 ∧ |(f n) 0| ≤ K ∧
      ∀ w : List (Fin m), 0 < w.length →
        let r := pairQ (f n) ((discrete A w).mulVec startLine)
        r ≠ 0 → 1 / (B : ℚ)^w.length ≤ |r|

/-- Correctness of the line separation, also at the line at infinity. -/
def Separated (A : Table m 2) (δ : ℚ) (e : ℕ) : Prop :=
  (Halt e → ∃ w,
    let y := (discrete A w).mulVec startLine
    y 1 ≠ 0 ∧ y 0 = δ*y 1) ∧
  (¬ Halt e → ∀ w,
    let y := (discrete A w).mulVec startLine
    y 0 = 0 ∨ 2 * |y 1| ≤ |y 0|)

/-- Only the final letter depends on δ. Its upper entry extends to a nonzero value
at δ = 0, as used in the proof of Lemma 9.2. -/
def release (D c δ : ℚ) (A : Table m 2) : Table (m+1) 2 :=
  appendMode A (affineLetter D (c + D*δ))

/-- One algorithm for every pair of input and positive rational δ at most 1/2. -/
def SeparationLetters (D R : ℚ) (A : ℕ → Table m 2) (c : ℕ → ℚ) : Prop :=
  EffectiveTable A ∧ EffectiveRat c ∧
  ∃ f : ℕ × Bits → Bits, Computable f ∧
    ∀ (e : ℕ) (δ : ℚ), 0 < δ → δ ≤ 1/2 →
      let L := release D (c e) δ (A e)
      c e ≠ 0 ∧ f (e, ratCode δ) = encode L ∧ LetterList D R L ∧ Separated L δ e

-- block Boost
/-- Symmetric matrix in the coordinates of (8.1). -/
def storeSym (X : Vec 3) : Mat 2 := !![X 0 + X 1,X 2;X 2,X 0 - X 1]

/-- Half trace, half difference and the off-diagonal entry. -/
def symCoords (Y : Mat 2) : Vec 3 :=
  ![(Y 0 0 + Y 1 1)/2, (Y 0 0 - Y 1 1)/2, Y 0 1]

/-- The least eigenvalue in these coordinates. -/
def leastValue (X : Vec 3) : ℝ := X 0 - Real.sqrt (X 1 ^ 2 + X 2 ^ 2)

/-- The normalized action in (8.2). All matrices in the circuit have positive determinant. -/
def symAction (M : RatMat 2) (X : Vec 3) : Vec 3 :=
  let A := realMat M
  symCoords (A.det⁻¹ • (A * storeSym X * A.transpose))

/-- Boost (8.3) with spatial direction d and rapidity θ. -/
def boost (v : Vec 2) (θ : ℝ) : Mat 3 :=
  let c := Real.cosh θ
  let s := Real.sinh θ
  !![c,s*v 0,s*v 1;
     s*v 0,1+(c-1)*(v 0)^2,(c-1)*v 0*v 1;
     s*v 1,(c-1)*v 0*v 1,1+(c-1)*(v 1)^2]

/-- A rational boost, allowing irrational parameters. -/
def IsBoost (B : RatMat 3) : Prop :=
  ∃ (v : Vec 2) (θ : ℝ), length₂ v = 1 ∧ 0 < θ ∧ realMat B = boost v θ

/-- One optional edge between two common runs of boosts. -/
def OptionalEdge (M : RatMat 2) (K : ℕ) : Prop :=
  ∃ (first last : List (RatMat 3)) (U V : RatMat 3),
    first.length + last.length + 1 ≤ K ∧ (∀ B ∈ first ++ last, IsBoost B) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ realMat U = boost ![1,0] a ∧
      realMat V = boost ![1,0] b) ∧
    last.reverse.prod * U * first.reverse.prod = 1 ∧
    ∀ X, (realMat (last.reverse.prod * V * first.reverse.prod)).mulVec X = symAction M X

-- block Circuit
/-- A destination has one embedding and one or two incoming readouts. Slots name
operations, vertices name storage maps. Vertex numbers are zero-based. -/
structure Circuit (n h : ℕ) where
  vertex : Fin h → Fin n
  root : Fin h
  pre : Fin n
  U : Fin n → Embed
  V : Fin h → Matrix (Fin 3) (Fin 5) ℚ
  G : ℕ

/-- The rank-three projection attached to each operation, with optional choices separate. -/
def projections (C : Circuit n h) : Table h 5 := fun i => C.U (C.vertex i) * C.V i

/-- The stored state corresponding to the square of (0,1). -/
def storedStart : QVec 3 := ![1/2,-1/2,0]

/-- Column z at the root. -/
def rootColumn (C : Circuit n h) : QVec 5 :=
  (C.U (C.vertex C.root)).mulVec storedStart

/-- Column immediately before the root, with the inverse of the last transition. -/
def priorColumn (C : Circuit n h) : QVec 5 :=
  (C.U C.pre).mulVec (((C.V C.root * C.U C.pre)⁻¹).mulVec storedStart)

/-- Convert a rational rectangular matrix to the corresponding real matrix. -/
def rectReal (U : Matrix (Fin n) (Fin h) ℚ) : Matrix (Fin n) (Fin h) ℝ :=
  U.map (fun x => (x : ℝ))

/-- Consecutive polygon vertices, including the closing edge. -/
def NextVertex (j i : Fin n) : Prop := i.val = (j.val+1) % n

/-- A closed even circuit with a unique last operation into the root. -/
def Incidence (C : Circuit n h) : Prop :=
  2 < n ∧ 2 ∣ n ∧ (C.vertex C.root).val = 0 ∧ C.pre.val + 1 = n ∧
  (∀ i, (C.vertex i).val = 0 → i = C.root) ∧
  (∀ j, ∃ i, C.vertex i = j) ∧
  ∀ j, (Finset.univ.filter (fun i => C.vertex i = j)).card ≤ 2

/-- The three cases of the readout in Lemma 8.3 and the proper cone conclusion. -/
def JumpBounds (C : Circuit n h) (L : ℝ) : Prop :=
  Incidence C ∧ ProperCone (polygonCone C.U) ∧ ∀ i,
    let V := C.V i
    let k := C.vertex i
    V * C.U k = 1 ∧ Projection 3 (projections C i) ∧
    (∀ x ∈ polygonCone C.U, Lorentz ((rectReal V).mulVec x)) ∧
    (∀ j, NextVertex j k → ∃ (a θ : ℝ) (v : Vec 2), 0 < a ∧ 0 < θ ∧
      length₂ v = 1 ∧ realMat (V * C.U j) = a • boost v θ) ∧
    ∀ j, j ≠ k → ¬ NextVertex j k →
      ∀ X, Lorentz X → L * X 0 ≤ leastValue ((realMat (V * C.U j)).mulVec X)

/-- Include the final arrival by V₀, also for an empty product. -/
def itinerary (C : Circuit n h) (j : Fin n) (w : List (Fin h)) : List (Fin n) :=
  j :: (w.map C.vertex ++ [C.vertex C.root])

/-- Repeated vertices are stays, including changes of option at a vertex. -/
def Forward (C : Circuit n h) (j : Fin n) (w : List (Fin h)) : Prop :=
  (itinerary C j w).IsChain (fun s t => s = t ∨ NextVertex s t)

/-- Number of actual changes of vertex, including a possible last change. -/
def moves (C : Circuit n h) (j : Fin n) (w : List (Fin h)) : ℕ :=
  let p := itinerary C j w
  ((p.zip p.tail).filter fun a => decide (a.1 ≠ a.2)).length

/-- Full linear action on all root data. -/
def readCircuit (C : Circuit n h) (w : List (Fin h)) (X : Vec 3) : Vec 3 :=
  (realMat (C.V C.root * discrete (projections C) w * C.U (C.vertex C.root))).mulVec X

/-- The action of each complete circuit and the ability to realize every ordered
subsequence of the two blocks, including empty or single-letter choices. -/
def CircuitActions (A : Table m 2) (C : Circuit n h) : Prop :=
  let j := C.vertex C.root
  let seq := List.finRange m ++ List.finRange m
  let Acts := fun (w : List (Fin h)) (p : List (Fin m)) =>
    ∀ X, readCircuit C w X = ((C.G : ℝ)^4) • symAction (discrete A p) X
  (∀ w, Forward C j w → moves C j w = n →
    (∃ p, List.Sublist p seq ∧ Acts w p) ∧
    ∀ X, Lorentz X →
      2 * X 0 ≤ readCircuit C w X 0 ∧ 2 * leastValue X ≤ leastValue (readCircuit C w X)) ∧
  ∀ p, List.Sublist p seq → ∃ w, Forward C j w ∧ moves C j w = n ∧ Acts w p

/-- Lemma 8.4, uniformly over all path lengths and all numbers of jumps. -/
def PathsFrom (A : Table m 2) (C : Circuit n h) (j : Fin n) (y : QVec 5) : Prop :=
  ∀ w : List (Fin h),
    let X := asReal ((C.V C.root * discrete (projections C) w).mulVec y)
    (¬ Forward C j w → 4 ≤ leastValue X) ∧
    (Forward C j w → ∃ (r : ℕ) (p : List (Fin m)),
      moves C j w = n*r + (if j = C.pre then 1 else 0) ∧ p.length ≤ 2*m*r ∧
        X = ((C.G : ℝ)^(4*r)) • symAction (discrete A p) (asReal storedStart))

/-- The same rational data realize the actions and both path estimates. -/
def Polygon (A : Table m 2) (C : Circuit n h) (L : ℝ) : Prop :=
  1 < C.G ∧ JumpBounds C L ∧ CircuitActions A C ∧
  (C.V C.root * C.U C.pre).det ≠ 0 ∧
  (projections C C.root).mulVec (priorColumn C) = rootColumn C ∧
  PathsFrom A C (C.vertex C.root) (rootColumn C) ∧ PathsFrom A C C.pre (priorColumn C)

/-- Binary encoding of the entire rational circuit, including its incidence and gain. -/
def circuitCode (C : Circuit n h) : Bits :=
  natCode n ++ natCode h ++ natCode C.root.val ++ natCode C.pre.val ++ natCode C.G ++
    (List.ofFn fun i => natCode (C.vertex i).val).flatten ++
    (List.ofFn fun j => rectCode (C.U j)).flatten ++
    (List.ofFn fun i => rectCode (C.V i)).flatten

-- block Layout
/-- Rational geometric data for Construction 8.2. The normal and displacement are
per vertex, the correction map is per slot. -/
structure Layout (n h : ℕ) where
  p : Fin n → QVec 2
  b : Fin n → QVec 2
  direction : Fin n → QVec 2
  A : Fin n → RatMat 2
  offset : Fin n → RatMat 2
  correction : Fin h → Matrix (Fin 3) (Fin 2) ℚ
  ε : ℚ

/-- The explicit storage and readout formulas (8.11) in the order (t,p,Y). -/
def LayoutMaps (C : Circuit n h) (D : Layout n h) : Prop :=
  (∀ (i : Fin n) (t : ℚ) (x : QVec 2),
    let y := (D.A i).mulVec x
    let p := t • D.p i + (D.offset i).mulVec y
    (C.U i).mulVec ![t,x 0,x 1] = ![t,p 0,p 1,y 0,y 1]) ∧
  ∀ (s : Fin h) (t : ℚ) (p y : QVec 2),
    let i := C.vertex s
    let x := ((D.A i)⁻¹).mulVec y
    (C.V s).mulVec ![t,p 0,p 1,y 0,y 1] =
      ![t,x 0,x 1] + (D.correction s).mulVec (p - t • D.p i - (D.offset i).mulVec y)

/-- Supporting lines, positive diagonal frames and opposite displacements. -/
def LayoutGeometry (C : Circuit n h) (D : Layout n h) : Prop :=
  0 < D.ε ∧ D.offset (C.vertex C.root) = 0 ∧ Function.Injective D.p ∧
  (∀ i, ∃ a : QVec 2, (∀ k, 0 < a k) ∧ D.A i = Matrix.diagonal a) ∧
  (∀ i j : Fin n, j.val = (i.val + n/2) % n →
    D.p j = -D.p i ∧ D.b j = -D.b i ∧ D.direction j = D.direction i) ∧
  ∀ i j, NextVertex j i →
    pairQ (D.b i) (D.p j - D.p i) = 0 ∧
    D.offset j - D.offset i = D.ε • outer (D.b i) (D.direction i) ∧
    ∀ k, k ≠ i → k ≠ j → 0 < pairQ (D.b i) (D.p k - D.p i)

/-- The predecessor equations (8.4), (8.9) and (8.10), with a common positive
multiple of the spatial direction at a destination. -/
def LayoutEdges (C : Circuit n h) (D : Layout n h) : Prop :=
  ∀ s j, NextVertex j (C.vertex s) →
    let i := C.vertex s
    let w := D.p j - D.p i
    let T := D.correction s
    ∃ (a θ μ γ : ℝ) (v : Vec 2),
      0 < a ∧ 0 < θ ∧ 0 < γ ∧ length₂ v = 1 ∧
      a * Real.exp (-θ) < μ ∧ μ < a * Real.exp θ ∧
      realMat ((D.A i)⁻¹ * D.A j) = a • (1 : Mat 2) + (μ-a) • outer v v ∧
      asReal (Matrix.vecMul (D.direction i) (D.A j)) = γ • v ∧
      realMat (C.V s * C.U j) = a • boost v θ ∧
      asReal (T.mulVec w) = Fin.cons (a * Real.cosh θ - 1) ((a * Real.sinh θ) • v) ∧
      (D.ε : ℝ) • asReal (T.mulVec (D.b i)) =
        γ⁻¹ • Fin.cons (a * Real.sinh θ) ((a * Real.cosh θ - μ) • v)

/-- A common realization of all the equations of the polygon construction. -/
def HasLayout (C : Circuit n h) : Prop :=
  ∃ D, LayoutMaps C D ∧ LayoutGeometry C D ∧ LayoutEdges C D

-- block Readouts
/-- The row X ↦ f X fᵀ on symmetric triples, then read out at the root. -/
def squareRow (C : Circuit n h) (f : QVec 2) : QVec 5 :=
  Matrix.vecMul ![(f 0)^2+(f 1)^2,(f 0)^2-(f 1)^2,2*f 0*f 1] (C.V C.root)

/-- The two rows in Lemma 9.2. The factor 4/(3δ²) applies only to the second row. -/
def signs (C : Circuit n h) (δ : ℚ) (second : Bool) : QVec 5 :=
  let b := 3 * δ^2 / 4
  let c := if second then b else 0
  (if second then b⁻¹ else 1) • Matrix.vecMul ![1+c,1-c,-2*δ] (C.V C.root)

/-- All mixed powers of a single average, with arbitrary real weights. -/
def PowerBound (C : Circuit n h) (f : QVec 5) (r : ℝ) : Prop :=
  ∀ p, Simplex p → ∀ k : ℕ,
    let y := (mix (realize (projections C)) p ^ k).mulVec (asReal (rootColumn C))
    r ≤ ∑ i, (f i : ℝ) * y i

/-- Spanning in the ambient space, Step 2 of Proposition 9.4. -/
def OrbitsSpan (C : Circuit n h) (u f : QVec 5) : Prop :=
  Submodule.span ℝ (Set.range (fun w =>
    asReal ((discrete (projections C) w).mulVec u))) = ⊤ ∧
  Submodule.span ℝ (Set.range (fun w =>
    asReal (Matrix.vecMul f (discrete (projections C) w)))) = ⊤

/-- Square readout on all projection words and all powers, with the very same
projections and row in the five-dimensional Lie algebra claim. -/
def SquareTest (A : Table m 2) (C : Circuit n h) (f : QVec 2) : Prop :=
  let P := projections C
  let z := rootColumn C
  let y := squareRow C f
  let L := realize (fiveTable P (outer z y))
  (∀ w,
    let b := pairQ y ((discrete P w).mulVec z)
    b = 0 ∨ 1 ≤ b) ∧
  (HitsRow A f ↔ ∃ w, pairQ y ((discrete P w).mulVec z) = 0) ∧
  PowerBound C y 1 ∧ OrbitsSpan C z y ∧ FullLie L ∧ Irreducible L

/-- Both signs must be witnessed by the same word. On nonacceptance the starts
in the two inequalities differ, and the bound on the mean holds on *all* inputs. -/
def SignTest (C : Circuit n h) (δ : ℚ) (e : ℕ) : Prop :=
  let z := rootColumn C
  let a := priorColumn C
  let g := signs C δ false
  let f := signs C δ true
  let P := projections C
  pairQ g z = 0 ∧ pairQ f a = 1 ∧ pairQ f z = 1 ∧
  (¬ Halt e → ∀ w,
    0 ≤ pairQ g ((discrete P w).mulVec z) ∧ 1 ≤ pairQ f ((discrete P w).mulVec a)) ∧
  (Halt e → ∃ w,
    pairQ g ((discrete P w).mulVec z) < 0 ∧ pairQ f ((discrete P w).mulVec z) < 0) ∧
  PowerBound C g 0 ∧ OrbitsSpan C z g ∧ OrbitsSpan C a f

/-- Proposition 9.4 for the actual sign readouts, with the positive lift of z and g₀
and the shifted return based at the pre-root column and g₁. -/
def SignLie (C : Circuit n h) (δ : ℚ) : Prop :=
  let P := projections C
  let z := rootColumn C
  let g := signs C δ false
  let L := realize (shifted (-1) (beforeGap P (priorColumn C) (signs C δ true)))
  FullLie L ∧ Irreducible L ∧
    ∃ (a : ℕ) (η : ℚ), 1 < a ∧ 0 < η ∧ PositiveLift P a η z g ∧
      let S := realize (liftTable P a η z g)
      FullLie S ∧ Irreducible S ∧ CriticalMetzler S ∧ ∀ i, IntegralDiagonal (S i)

-- block SineData
/-- Auxiliary old mode of Example 5.3 in the original, pre-similarity coordinates. -/
def sineD : RatMat 3 := !![0,0,0;0,-4,-1;0,1,-4]

/-- Column in the rank-one return of Example 5.3. -/
def sineU : QVec 3 := ![1,1/4,0]

/-- Evaluating row of Example 5.3. -/
def sineF : QVec 3 := ![1,0,1/4]

/-- Return at rate one, in the same coordinates as the old mode. -/
def sineC : RatMat 3 := outer sineU sineF - 1

/-- Both listed modes are available at multiples of π. -/
def sineAux : Family 2 3 := ![realMat sineD,realMat sineC]

-- block SixInput
/-- The fixed-length language in dimension six. Every strictly Metzler table
of this shape qualifies, independently of its spectra and how it was produced. -/
def SixMetzler (k : ℕ) : Problem :=
  fun m d A => m = k ∧ d = 6 ∧ ∀ i, StrictMetzler (realize A i)

-- block Blueprint
/-- The concrete operations of a single optional block, in chronological order. -/
structure LetterBlock where
  before : List (RatMat 3)
  skipOp : RatMat 3
  takeOp : RatMat 3
  after : List (RatMat 3)

/-- The two implementations supplied by Lemma 8.1, now with named operations. -/
def BlockFor (M : RatMat 2) (B : LetterBlock) : Prop :=
  (∀ H ∈ B.before ++ B.after, IsBoost H) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ realMat B.skipOp = boost ![1,0] a ∧
    realMat B.takeOp = boost ![1,0] b) ∧
  B.after.reverse.prod * B.skipOp * B.before.reverse.prod = 1 ∧
  ∀ X, (realMat (B.after.reverse.prod * B.takeOp * B.before.reverse.prod)).mulVec X =
    symAction M X

/-- An edge entering a destination. The matrix fields are unscaled boosts.
Only an optional edge has a second operation, tagged by its input letter. -/
structure EdgeSpec (m : ℕ) where
  a : ℚ
  μ : ℚ
  destFrame : RatMat 2
  firstOp : RatMat 3
  secondOp : Option (Fin m × RatMat 3)
  amplifier : Bool

/-- Identity frames and unit scalars on common edges of a letter. -/
def commonEdge (m : ℕ) (H : RatMat 3) : EdgeSpec m := ⟨1,1,1,H,none,false⟩

/-- A false choice skips the tagged letter. A true choice takes it. -/
def letterEdges (i : Fin m) (B : LetterBlock) : List (EdgeSpec m) :=
  B.before.map (commonEdge m) ++
    [⟨1,1,1,B.skipOp,some (i,B.takeOp),false⟩] ++ B.after.map (commonEdge m)

/-- Formula (8.3) at E = exp θ, for the four signed axes of (8.5). -/
def axisBoost (E : ℚ) (v : QVec 2) : RatMat 3 :=
  let c := (E + E⁻¹)/2
  let s := (E - E⁻¹)/2
  !![c,s*v 0,s*v 1;
     s*v 0,1+(c-1)*(v 0)^2,(c-1)*v 0*v 1;
     s*v 1,(c-1)*v 0*v 1,1+(c-1)*(v 1)^2]

/-- The four columns of (8.5), in order. All use the very same E. -/
def amplificationEdges (m G : ℕ) (E : ℚ) : List (EdgeSpec m) :=
  let g := (G : ℚ)
  [⟨g,g⁻¹,Matrix.diagonal ![g,g⁻¹],axisBoost E ![1,0],none,true⟩,
   ⟨g,g⁻¹,1,axisBoost E ![0,1],none,true⟩,
   ⟨1,1,1,axisBoost E ![0,-1],none,true⟩,
   ⟨1,1,1,axisBoost E ![-1,0],none,true⟩]

/-- All data chosen before ε in Construction 8.2. The fields are finite and
rational. Slots are independently numbered, so they need an incidence map. -/
structure Preset (m n h : ℕ) where
  blocks : Fin m → LetterBlock
  G : ℕ
  E : ℚ
  edge : Fin n → EdgeSpec m
  p : Fin n → QVec 2
  b : Fin n → QVec 2
  column : Fin n → QVec 2
  vertex : Fin h → Fin n
  alt : Fin h → Bool
  root : Fin h
  pre : Fin n

/-- One copy of the letters in the input order followed by the gain operations. -/
def halfEdges (P : Preset m n h) : List (EdgeSpec m) :=
  (List.finRange m).flatMap (fun i => letterEdges i (P.blocks i)) ++
    amplificationEdges m P.G P.E

/-- There is always a primary choice. A second one exists only on optional edges. -/
def Enabled (P : Preset m n h) (i : Fin n) (b : Bool) : Prop :=
  b = false ∨ (P.edge i).secondOp.isSome = true

/-- The unscaled operation prescribed by the slot. Unavailable choices are
excluded by FixedSlots. -/
def slotBoost (P : Preset m n h) (s : Fin h) : RatMat 3 :=
  let e := P.edge (P.vertex s)
  if P.alt s then (e.secondOp.map Prod.snd).getD e.firstOp else e.firstOp

/-- The order of destinations is 1,...,N−1,0. There is exactly one slot for
each available operation, with independent slots on the opposite copy. -/
def FixedSlots (P : Preset m n h) : Prop :=
  2 < n ∧ 2 ∣ n ∧ (P.vertex P.root).val = 0 ∧ P.pre.val + 1 = n ∧
  (List.ofFn P.edge).rotateLeft 1 = halfEdges P ++ halfEdges P ∧
  (∀ s, Enabled P (P.vertex s) (P.alt s)) ∧
  ∀ i b, Enabled P i b → ∃! s, P.vertex s = i ∧ P.alt s = b

/-- Noncollinearity and strict inward supports give the cyclic order.
The common sum of opposite vertices is twice the center. -/
def FixedPolygon (P : Preset m n h) : Prop :=
  Function.Injective P.p ∧
  (∃ z : QVec 2, ∀ i j : Fin n, j.val = (i.val + n/2) % n →
    P.p i + P.p j = z ∧ P.b j = -P.b i ∧ P.column j = P.column i) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    let u := P.p j - P.p i
    let v := P.p k - P.p i
    u 0 * v 1 ≠ u 1 * v 0) ∧
  ∀ i j, NextVertex j i →
    pairQ (P.b i) (P.p j - P.p i) = 0 ∧
    ∀ k, k ≠ i → k ≠ j → 0 < pairQ (P.b i) (P.p k - P.p i)

/-- Prescribed hᵢ. For a unit vector a zero coordinate identifies a signed axis.
The rapidity is a real witness for an already fixed rational matrix. -/
def FixedColumns (P : Preset m n h) : Prop :=
  ∀ s, let i := P.vertex s
       let e := P.edge i
       ∃ (v : Vec 2) (θ : ℝ), length₂ v = 1 ∧ 0 < θ ∧
         realMat (slotBoost P s) = boost v θ ∧
         (e.amplifier = true → Real.exp θ = (P.E : ℝ)) ∧
         (if e.amplifier = true ∨ e.secondOp.isSome = true then asReal (P.column i) = v
          else asReal (P.column i) = Real.sinh θ • v ∨
            ((v 0 = 0 ∨ v 1 = 0) ∧ asReal (P.column i) = v))

/-- Preceding choices only. In particular there is no displacement, circuit,
path bound or cone hypothesis here. Existence is a separate obligation. -/
def FixedData (A : Table m 2) (P : Preset m n h) : Prop :=
  1 < P.G ∧ (P.G : ℚ)^2 < P.E ∧ (∀ i, BlockFor (A i) (P.blocks i)) ∧
  FixedSlots P ∧ FixedPolygon P ∧ FixedColumns P

/-- Equations (8.4) and (8.10) for the actual slot. Its boost, a, μ, frame and
column have already been chosen. Neither a fitted product nor a new edge is used. -/
def PrescribedRead (P : Preset m n h) (D : Layout n h) : Prop :=
  ∀ s j, NextVertex j (P.vertex s) →
    let i := P.vertex s
    let e := P.edge i
    let a := (e.a : ℝ)
    let μ := (e.μ : ℝ)
    let T := D.correction s
    ∃ (v : Vec 2) (θ γ : ℝ), length₂ v = 1 ∧ 0 < θ ∧ 0 < γ ∧ 0 < a ∧
      realMat (slotBoost P s) = boost v θ ∧
      a * Real.exp (-θ) < μ ∧ μ < a * Real.exp θ ∧
      realMat ((D.A i)⁻¹ * D.A j) = a • (1 : Mat 2) + (μ-a) • outer v v ∧
      asReal (Matrix.vecMul (P.column i) (D.A j)) = γ • v ∧
      asReal (T.mulVec (P.p j - P.p i)) =
        Fin.cons (a * Real.cosh θ - 1) ((a * Real.sinh θ) • v) ∧
      (D.ε : ℝ) • asReal (T.mulVec (P.b i)) =
        γ⁻¹ • Fin.cons (a * Real.sinh θ) ((a * Real.cosh θ - μ) • v)

/-- The same marked polygon, offsets (8.9), corrections (8.10), maps (8.11),
stay, rank and the exact rational predecessor operation, even before choosing L. -/
def Realizes (P : Preset m n h) (ε : ℚ) (C : Circuit n h) : Prop :=
  0 < ε ∧ C.vertex = P.vertex ∧ C.root = P.root ∧ C.pre = P.pre ∧ C.G = P.G ∧
  Incidence C ∧
  (∃ D : Layout n h, D.ε = ε ∧ D.p = P.p ∧ D.b = P.b ∧ D.direction = P.column ∧
    D.A = (fun i => (P.edge i).destFrame) ∧ D.offset (P.vertex P.root) = 0 ∧
    (∀ i j, NextVertex j i →
      D.offset j - D.offset i = ε • outer (P.b i) (P.column i)) ∧
    PrescribedRead P D ∧ LayoutMaps C D) ∧
  ∀ s, let i := P.vertex s
       C.V s * C.U i = 1 ∧ Projection 3 (projections C s) ∧
       ∀ j, NextVertex j i → C.V s * C.U j = (P.edge i).a • slotBoost P s

/-- Read a letter exactly on a move into its second slot, never on a stay.
The final arrival at the root is part of the itinerary. -/
def takenLetters (P : Preset m n h) (j : Fin n) (w : List (Fin h)) : List (Fin m) :=
  ((j :: w.map P.vertex).zip (w ++ [P.root])).filterMap fun step =>
    let s := step.2
    if step.1 ≠ P.vertex s ∧ P.alt s = true then
      (P.edge (P.vertex s)).secondOp.map Prod.fst
    else none

/-- Turns have independent choices at all destinations, including the two copies
and subsequent visits. An actual slot selector works for all finite schedules. -/
def IndependentVisits (P : Preset m n h) (C : Circuit n h) : Prop :=
  ∃ pick : Fin n → Bool → Fin h,
    (∀ i b, Enabled P i b → P.vertex (pick i b) = i ∧ P.alt (pick i b) = b) ∧
    ∀ turns : List (Fin n → Bool), (∀ b ∈ turns, ∀ i, Enabled P i (b i)) →
      let w := turns.flatMap fun b => (List.ofFn fun i => pick i (b i)).rotateLeft 1
      let j := P.vertex P.root
      Forward C j w ∧ moves C j w = n * turns.length ∧
      takenLetters P j w = turns.flatMap (fun b =>
        ((List.finRange n).rotateLeft 1).filterMap fun i =>
          if b i then (P.edge i).secondOp.map Prod.fst else none)

/-- Equation (8.6) with the actual chronological list of selected letters.
The inverse in the second start cancels the unique last edge. -/
def SelectedActions (A : Table m 2) (P : Preset m n h) (C : Circuit n h) : Prop :=
  IndependentVisits P C ∧
  (∀ w, Forward C (P.vertex P.root) w →
    let p := takenLetters P (P.vertex P.root) w
    ∃ r : ℕ, moves C (P.vertex P.root) w = n*r ∧ p.length ≤ 2*m*r ∧
      ∀ X, readCircuit C w X = ((P.G : ℝ)^(4*r)) • symAction (discrete A p) X) ∧
  ∀ w, Forward C P.pre w →
    let p := takenLetters P P.pre w
    ∃ r : ℕ, moves C P.pre w = n*r + 1 ∧ p.length ≤ 2*m*r ∧
      asReal ((C.V C.root * discrete (projections C) w).mulVec (priorColumn C)) =
        ((P.G : ℝ)^(4*r)) • symAction (discrete A p) (asReal storedStart)

/-- Both estimates after (8.6) on every subsequence of the doubled block.
This is required of the large-gain choices alone. -/
def Doubles (A : Table m 2) (G : ℕ) : Prop :=
  ∀ p, List.Sublist p (List.finRange m ++ List.finRange m) →
    ∀ X, Lorentz X →
      let Y := ((G : ℝ)^4) • symAction (discrete A p) X
      2 * X 0 ≤ Y 0 ∧ 2 * leastValue X ≤ leastValue Y

/-- A concrete realization including its forward actions, without a jump bound. -/
def Implemented (A : Table m 2) (P : Preset m n h) (ε : ℚ) (C : Circuit n h) : Prop :=
  Realizes P ε C ∧ SelectedActions A P C

/-- Encode both lists of common boosts with lengths, enclosing the two options. -/
def blockCode (B : LetterBlock) : Bits :=
  natCode B.before.length ++ (B.before.map rectCode).flatten ++
    rectCode B.skipOp ++ rectCode B.takeOp ++ natCode B.after.length ++
    (B.after.map rectCode).flatten

/-- Include both flags, the optional letter index and its matrix when present. -/
def edgeCode (e : EdgeSpec m) : Bits :=
  ratCode e.a ++ ratCode e.μ ++ rectCode e.destFrame ++ rectCode e.firstOp ++
    [e.amplifier] ++ match e.secondOp with
    | none => [false]
    | some (i,H) => [true] ++ natCode i.val ++ rectCode H

/-- A self-delimiting code for every field fixed before ε. No real parameter
or unencoded choice of polygon, frame, slot order or operation is an input. -/
def presetCode (P : Preset m n h) : Bits :=
  natCode m ++ natCode n ++ natCode h ++ natCode P.G ++ ratCode P.E ++
    natCode P.root.val ++ natCode P.pre.val ++
    (List.ofFn fun i => blockCode (P.blocks i)).flatten ++
    (List.ofFn fun i => edgeCode (P.edge i) ++ vectorCode (P.p i) ++
      vectorCode (P.b i) ++ vectorCode (P.column i)).flatten ++
    (List.ofFn fun s => natCode (P.vertex s).val ++ [P.alt s]).flatten

end OpenLoop
end
