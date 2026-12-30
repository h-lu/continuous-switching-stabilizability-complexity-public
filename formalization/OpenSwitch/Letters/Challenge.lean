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
# Two unconstrained planar product problems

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

/-- Lemma 7.1. Both reductions have a common rational spectral pair and a common
exterior. The second list has fixed length independent of input and δ. -/
theorem planar_letters :
  CompleteNat Halt ∧
    ∃ (D R : ℚ) (m k B : ℕ) (A : Table m 2) (f : ℕ → QVec 2)
      (M : ℕ → Table k 2) (c : ℕ → ℚ),
      0 < m ∧ 0 < k ∧ EqualityLetters D R A f B ∧ SeparationLetters D R M c := by
  sorry

end OpenLoop
end
