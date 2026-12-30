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
# Rank-one returns and positive coordinates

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

-- Original definitions that supply shared numeral instances.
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

/-- Arrow matrix (3.1), with the parameter row at the bottom. -/
def arrow {K : Type} [Field K] (M : Matrix (Fin n) (Fin n) K)
    (a b : K) (p : Fin n → K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  border ((-a) • (1 : Matrix (Fin n) (Fin n) K)) (M.mulVec p) p (-b)

/-- Larger root of the quadratic factor in (3.2) when h is nonnegative. -/
def root (a b h : ℝ) : ℝ := (-a - b + Real.sqrt ((a-b)^2 + 4*h)) / 2

-- Original definitions that supply shared numeral instances.
-- block Graphs
/-- Ordered adjacency bits. Simplicity is imposed separately. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

/-- The matrix I + C in (1.2). -/
def graphM (G : Graph n) : RatMat n :=
  Matrix.of fun i j => if i = j ∨ G i j = true then 1 else 0

/-- Rational b at the indicated target size, used only for j at least two. -/
def graphB (j : ℕ) : ℚ := 1 / ((j : ℚ) - 1)

/-- Vlassis–Jungers ordered rational matrix list. -/
def graphTable (G : Graph n) (j : ℕ) : Table n (n+1) :=
  fun i => arrow (graphM G) 1 (graphB j) (unit i)

/-- The short listed period in Corollary 3.3, in the supplied order. -/
def graphPeriod (G : Graph n) (j : ℕ) (w : List (Fin n)) : Word (n+1) :=
  w.map fun i => (1 / (16 * (j : ℝ)^2 * ((j : ℝ)-1)), realize (graphTable G j) i)

-- block Positive
/-- Metzler matrices may have zero off-diagonal entries. -/
def Metzler (B : Mat d) : Prop := ∀ i j, i ≠ j → 0 ≤ B i j

/-- Every off-diagonal entry is strictly positive. -/
def StrictMetzler (B : Mat d) : Prop := ∀ i j, i ≠ j → 0 < B i j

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

-- Original definitions that supply shared numeral instances.
-- block Rounding
/-- Evaluate an integer polynomial over the reals. -/
def evalZ {q : ℕ} (F : MvPolynomial (Fin q) ℤ) (x : Vec q) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) x F

/-- The weighted strict test H_e in (5.6). The variable y is stored at index zero of y. -/
def residual {q : ℕ} (ν : ℕ) (F : MvPolynomial (Fin (q+1)) ℤ)
    (x y : Vec (q+1)) : ℝ :=
  let B := 1 + ∑ i, x i
  let L := 1 + (ν : ℝ) * 2^ν * ∑ α ∈ F.support, |(F.coeff α : ℝ)|
  (100 * L * B^(ν+1))^2 *
    ((∑ i, Real.sin (x i)^2) + ((x 0 - 3)*(4 - x 0) - y 0)^2 + evalZ F x ^ 2 +
      ∑ i : Fin q, (x i.succ - 1 - y i.succ)^2)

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

/-- Lemma 5.1, first part. Every positive real duration is quantified before passing
to arbitrary measurable endpoints in the enlarged hull. Includes the constrained
listed version in the proof. -/
theorem obstruction_by_return :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (D : Family m d) (u f : Vec d) (b : ℝ),
    0 < b → gain f 1 u = 1 →
      let L := appendMode D (back b u f)
      ((∀ w, Legal D .listed .free w → 1 ≤ gain f (endpoint w) u) →
        (∀ X, FiniteEndpoint L .hull .free X → 1 ≤ gain f X u) ∧ ¬ Stable L .hull .free) ∧
      ∀ c, ValidClock c →
        (∀ w, Legal D .listed c w → 1 ≤ gain f (endpoint w) u) →
          ∀ w, Legal L .listed c w → 1 ≤ gain f (endpoint w) u := by
  sorry

/-- Lemma 5.1, fixed holds, free rescaling and the zero-gain endpoint. The last
clause admits the return already inside X and covers all clocks of Definition 2.1. -/
theorem success_by_return :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (D : Family m d) (u f : Vec d) (b : ℝ),
    0 < b → gain f 1 u = 1 →
      let C := back b u f
      let L := appendMode D C
      (∀ c, ValidClock c → ∀ w, Legal D .listed c w → |gain f (endpoint w) u| < 1 →
        ∃ T : ℝ, ∀ t : ℝ, T ≤ t → Duration c t → GoodPeriod L .listed c (w ++ [(t,C)])) ∧
      (∀ w, Legal D .listed .free w → gain f (endpoint w) u < 1 →
        ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ |gain f (endpoint (dilate θ w)) u| < 1 ∧
          ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
            GoodPeriod L .listed .free (dilate θ w ++ [(t,C)])) ∧
      (∀ a c, ValidClock c → ∀ X, FiniteEndpoint L a c X → gain f X u = 0 →
        optimal L a c ≤ -b/2) ∧
      (Commuting D → Stable L .hull .free → TwoHolds D C .free) := by
  sorry

/-- Construction 5.2. The choices work for all rational rows in a fixed bounded box.
The uniform assertion covers the normalized rows used in the proof of B. -/
theorem positive_lift :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Table m d) (v : QVec d) (B : ℚ),
    0 < B → ∃ (a₀ : ℕ) (η₀ : ℚ), 0 < a₀ ∧ 0 < η₀ ∧
      ∀ (a : ℕ) (η : ℚ), a₀ ≤ a → 0 < η → η ≤ η₀ →
        ∀ f : QVec d, pairQ f v = 0 → (∀ j, |f j| ≤ B) → PositiveLift L a η v f := by
  sorry

/-- Example 5.3. The exact auxiliary gain, all listed grid evaluations, the
physical pair, the open segment and both switching conclusions. -/
theorem sine_example :
  let S := basisChange 2
  let f := asReal sineF
  let u := asReal sineU
  S.det ≠ 0 ∧
    sinePair 0 = realMat (S * sineD * S⁻¹) ∧ sinePair 1 = realMat (S * sineC * S⁻¹) ∧
    (∀ t : ℝ, 0 ≤ t →
      gain f (flow (realMat sineD) t) u = 1 + Real.exp (-4*t) * Real.sin t / 16) ∧
    (∀ q : ℕ, gain f (flow (realMat sineD) ((q : ℝ)*Real.pi)) u = 1) ∧
    (∀ w, Legal sineAux .listed (.grid Real.pi 1) w → gain f (endpoint w) u = 1) ∧
    CriticalMetzler sinePair ∧ ¬ Static sinePair ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ eig ((1-p) • sinePair 0 + p • sinePair 1)) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      GoodPeriod sinePair .listed .free [(3*Real.pi/2,sinePair 0),(t,sinePair 1)]) ∧
    ¬ Stable sinePair .listed (.grid Real.pi 1) := by
  sorry

end OpenLoop
end
