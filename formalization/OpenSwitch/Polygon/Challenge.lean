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
# Planar letters, rational projections and long paths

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

-- block Append
/-- Append the return at the last index, preserving all earlier indices. -/
def appendMode {K : Type} (L : Fin m → K) (R : K) : Fin (m+1) → K :=
  Fin.lastCases (motive := fun _ => K) R L

/-- Outer product of the column u and row f. -/
def outer {K : Type} [Mul K] (u f : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => u i * f j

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

-- block Projection
/-- Orthogonality is not required of a projection. -/
def Projection (r : ℕ) (P : RatMat d) : Prop := P*P = P ∧ P.rank = r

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

/-- Lemma 8.1. A uniform bound on the number of boosts, with exactly one optional edge. -/
theorem optional_boosts :
  ∃ K : ℕ, ∀ (M : RatMat 2) (D : ℚ), 0 < D → D < 1 →
    PlanarSpectrum M D → OptionalEdge M K := by
  sorry

/-- Construction 8.2 and Lemmas 8.3–8.4. Every preset admits the prescribed
realization for each positive rational displacement and a choice for each real
jump bound. A sufficiently large gain also gives both arbitrary-path estimates. -/
theorem polygon_paths :
  ∀ (m : ℕ), 0 < m → ∀ (D : ℚ) (A : Table m 2), 0 < D → D < 1 →
    (∀ i, PlanarSpectrum (A i) D) →
    (∀ (n h : ℕ) (P : Preset m n h), FixedData A P →
      (∀ ε : ℚ, 0 < ε → ∃ C, Implemented A P ε C) ∧
      ∀ L : ℝ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
        0 < ε ∧ Implemented A P ε C ∧ JumpBounds C L) ∧
    ∀ K : ℕ, ∃ (n h : ℕ) (P : Preset m n h),
      K ≤ P.G ∧ FixedData A P ∧ Doubles A P.G ∧
      ∀ L : ℝ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
        0 < ε ∧ Implemented A P ε C ∧ K ≤ C.G ∧ HasLayout C ∧ Polygon A C L := by
  sorry

/-- Uniform rational construction. The preset is chosen before L. The same
total algorithm returns ε and the circuit for any valid preset, including the
one used by the original constructor on the list, D, jump bound and threshold. -/
theorem polygon_effective :
  ∃ f choose fit : Bits → Bits, Computable f ∧ Computable choose ∧ Computable fit ∧
    ∀ (m : ℕ), 0 < m → ∀ (D : ℚ) (A : Table m 2), 0 < D → D < 1 →
      (∀ i, PlanarSpectrum (A i) D) →
      (∀ (n h : ℕ) (P : Preset m n h), FixedData A P →
        ∀ L : ℚ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
          0 < ε ∧ Implemented A P ε C ∧ JumpBounds C L ∧
          fit (encode A ++ ratCode D ++ presetCode P ++ ratCode L) =
            ratCode ε ++ circuitCode C) ∧
      ∀ K : ℕ, ∃ (n h : ℕ) (P : Preset m n h),
        K ≤ P.G ∧ FixedData A P ∧ Doubles A P.G ∧
        choose (encode A ++ ratCode D ++ natCode K) = presetCode P ∧
        ∀ L : ℚ, 0 < L → ∃ (ε : ℚ) (C : Circuit n h),
          0 < ε ∧ Implemented A P ε C ∧ K ≤ C.G ∧ HasLayout C ∧ Polygon A C L ∧
          fit (encode A ++ ratCode D ++ presetCode P ++ ratCode L) =
            ratCode ε ++ circuitCode C ∧
          f (encode A ++ ratCode D ++ ratCode L ++ natCode K) = circuitCode C := by
  sorry

end OpenLoop
end
