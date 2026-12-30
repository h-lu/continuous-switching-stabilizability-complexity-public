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
# Square and sign readouts on the actual constructions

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

-- block Shift
/-- Shift every listed generator by the same scalar. -/
def shifted (q : ℚ) (L : Table m d) : Table m d := fun i => L i - q • (1 : RatMat d)

-- block MachineSource
/-- Natural-number source problem. Program e runs on input zero. -/
def Halt (e : ℕ) : Prop := ((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom

/-- Natural index sets complete for the computably enumerable sets under total many-one maps. -/
def CompleteNat (P : ℕ → Prop) : Prop :=
  REPred P ∧ ¬ ComputablePred P ∧ ∀ Q : ℕ → Prop, REPred Q → Q ≤₀ P

-- Original definitions that supply shared numeral instances.
/-- Larger root of the quadratic factor in (3.2) when h is nonnegative. -/
def root (a b h : ℝ) : ℝ := (-a - b + Real.sqrt ((a-b)^2 + 4*h)) / 2

-- Original definitions that supply shared numeral instances.
-- block Plane
/-- Angular velocity on unit vectors, extended homogeneously to all planar vectors. -/
def angular (A : Mat 2) (x : Vec 2) : ℝ :=
  x 0 * A.mulVec x 1 - x 1 * A.mulVec x 0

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

-- block Cone
/-- A proper cone is closed, convex, pointed, nonempty in its interior, and closed under
nonnegative scaling. The topology of the coordinate space is the usual finite-dimensional one. -/
def ProperCone (K : Set (Vec d)) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (∀ x ∈ K, ∀ a : ℝ, 0 ≤ a → a • x ∈ K) ∧
    (∀ x ∈ K, -x ∈ K → x = 0) ∧ (interior K).Nonempty

-- block Lorentz
/-- The Lorentz cone of triples (half trace, spatial coordinates) in (8.1). -/
def Lorentz (X : Vec 3) : Prop := Real.sqrt (X 1 ^ 2 + X 2 ^ 2) ≤ X 0

/-- A rational linear embedding used at one polygon vertex. -/
abbrev Embed := Matrix (Fin 5) (Fin 3) ℚ

/-- The explicit Minkowski sum of the rational images of the cone, not an oracle for K. -/
def polygonCone (U : Fin n → Embed) : Set (Vec 5) :=
  {x | ∃ X : Fin n → Vec 3, (∀ i, Lorentz (X i)) ∧
    x = ∑ i, ((U i).map (fun a => (a : ℝ))).mulVec (X i)}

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

-- block Five
/-- Five-dimensional rational generators P-I, with a single varying return in the last slot. -/
def fiveTable (P : Table m 5) (R : RatMat 5) : Table (m+1) 5 :=
  fun i => appendMode P R i - 1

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

-- block GapList
/-- The unshifted list in the proof of Theorem 9.3. -/
def beforeGap (P : Table m 5) (a g : QVec 5) : Table (m+1) 5 :=
  appendMode (fun i => P i - 1) ((4 : ℚ) • (outer a g - 1))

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

/-- Lemma 9.1 and the five-dimensional part of Proposition 9.4. One fixed polygon
handles every n ≥ 2. The height condition uses twice the list length. -/
theorem square_readout :
  ∃ (D R : ℚ) (m n h B : ℕ) (A : Table m 2) (f : ℕ → QVec 2) (C : Circuit n h),
    0 < m ∧ EqualityLetters D R A f B ∧
    HasLayout C ∧ Polygon A C 1 ∧ 4*B^(2*(2*m)) ≤ C.G^4 ∧
    ∀ j : ℕ, 2 ≤ j → (f j) 0 < 0 ∧ SquareTest A C (f j) := by
  sorry

/-- Lemma 9.2 and the other parts of Proposition 9.4. The entire circuits, not just
the decision bit or a real-valued existence witness, are computable from the input. -/
theorem sign_readout :
  CompleteNat Halt ∧
  ∃ (D R : ℚ) (m K : ℕ) (A : ℕ → Table m 2) (c δ : ℕ → ℚ)
    (n h : ℕ → ℕ) (C : ∀ e, Circuit (n e) (h e)),
    0 < m ∧ SeparationLetters D R A c ∧ EffectiveRat δ ∧
    Computable (fun e => circuitCode (C e)) ∧
    ∀ e, 0 < δ e ∧ δ e ≤ 1/2 ∧ h e ≤ K ∧ HasLayout (C e) ∧
      Polygon (release D (c e) (δ e) (A e)) (C e) 1 ∧
      SignTest (C e) (δ e) e ∧ SignLie (C e) (δ e) := by
  sorry

end OpenLoop
end
