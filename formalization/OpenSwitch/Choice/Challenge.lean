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
# Theorem B and the static decision problem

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

/-- Proposition 4.1. The general and the restricted languages include their membership
reductions to the existential theory of the reals. -/
theorem static_complete :
  ERComplete (domain (fun _ _ _ => True)) (language constantProblem) ∧
    ERComplete (domain MetzlerMinusOne) (restricted MetzlerMinusOne constantProblem) := by
  sorry

/-- Proposition 4.2. The algorithm may depend on one fixed parameter. The other
parameter and all matrix entries are part of the bit input. -/
theorem static_fixed :
  (∀ r : ℕ, 0 < r → InP (restricted (fun m _ _ => m = r) constantProblem)) ∧
  (∀ r : ℕ, 0 < r → InP (restricted (fun _ d _ => d = r) constantProblem)) := by
  sorry

/-- Theorem B, one convexified piece with free duration. -/
theorem theorem_B_one :
  (∀ (m d : ℕ), 0 < m → 0 < d → ∀ L : Table m d,
    Pieces (realize L) .hull .free 1 ↔ Static (realize L)) ∧
  ERComplete (domain (fun _ _ _ => True)) (language (bounded .hull .free 1)) ∧
  (∀ r : ℕ, 0 < r → InP (restricted (fun m _ _ => m = r) (bounded .hull .free 1))) ∧
  (∀ r : ℕ, 0 < r → InP (restricted (fun _ d _ => d = r) (bounded .hull .free 1))) := by
  sorry

/-- Theorem B and the minimum-dwell extension following its proof. The two-piece
witnesses, the free listed equivalence, and the effective fixed-size construction
are required of one and the same map, independent of k and the physical dwell. -/
theorem theorem_B_many :
  CompleteNat Halt ∧
    ∃ (m d : ℕ) (D : Table m d) (C : ℕ → RatMat d), 0 < m ∧ 0 < d ∧
      TwoReduction D C ∧
      ∀ k : ℕ, 2 ≤ k → ∀ c, ValidClock c → ContinuousClock c → EffectiveClock c →
        FixedComplete (m+1) d (bounded .hull c k) ∧
        SigmaComplete (domain (fun _ _ _ => True)) (language (bounded .hull c k)) := by
  sorry

end OpenLoop
end
