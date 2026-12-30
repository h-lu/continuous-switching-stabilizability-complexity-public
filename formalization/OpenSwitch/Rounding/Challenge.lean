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
# Detecting integer witnesses by real durations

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

-- block Gain
/-- Bilinear evaluation of a real transition between the specified row and column. -/
def gain (f : Vec d) (X : Mat d) (u : Vec d) : ℝ := ∑ i, f i * X.mulVec u i

-- block Commute
/-- Pairwise commutation of the non-return generators. -/
def Commuting (D : Family m d) : Prop := ∀ i j, D i * D j = D j * D i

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

/-- Lemma 5.4 in the form independent of the choice of complete set. The only data
are a polynomial and its homogenizations. The conclusion includes rounding soundness. -/
theorem strict_rounding :
  ∀ (q ν : ℕ) (P : MvPolynomial (Fin (q+1)) ℤ)
    (F : ℕ → MvPolynomial (Fin (q+1)) ℤ), HomogeneousFamily ν P F →
    ∀ e,
      (∀ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) →
        residual ν (F e) x y < 1 → Rounded P e x) ∧
      (IntegerRoot P e ↔ ∃ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧
        residual ν (F e) x y < 1) ∧
      (IntegerRoot P e → ∃ x y : Vec (q+1), (∀ i, 0 < x i ∧ 0 < y i) ∧
        residual ν (F e) x y = 0) := by
  sorry

/-- The representation (5.5) and the commuting realization (5.7) for the source
of the many-piece reduction. Neither representation is an input hypothesis. -/
theorem integer_simulation :
  CompleteNat Halt ∧
    ∃ (q ν : ℕ) (P : MvPolynomial (Fin (q+1)) ℤ)
      (F : ℕ → MvPolynomial (Fin (q+1)) ℤ),
      HomogeneousFamily ν P F ∧ CoefficientFamily ν F ∧
      ∀ e, (Halt e ↔ IntegerRoot P e) ∧
        (Halt e ↔ ∃ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧
          residual ν (F e) x y < 1) ∧
        (Halt e → ∃ x y : Vec (q+1), (∀ i, 0 < x i ∧ 0 < y i) ∧
          residual ν (F e) x y = 0) := by
  sorry

end OpenLoop
end
