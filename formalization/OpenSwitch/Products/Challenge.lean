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
# Finite products and all observation times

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

/-- Proposition 2.2, background existence and finite real rates. The bound is independent
of the coefficient function and of the interval, even inside a hold. -/
theorem transition_bounds :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c →
      (rates L u c).Nonempty ∧
      ∀ A, Admissible L u c A →
        (∃ F, Fundamental A F) ∧
        ∀ F, Fundamental A F → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
          ∀ K : ℝ, 0 ≤ K → (∀ i, ‖L i‖ ≤ K) →
            Real.exp (-K*(t-s)) ≤ ‖F s t‖ ∧ ‖F s t‖ ≤ Real.exp (K*(t-s)) := by
  sorry

/-- The fixed-time listed approximation in (2.2), for every free endpoint. -/
theorem same_time_approximation :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) A F,
    Admissible L u .free A → Fundamental A F →
    ∀ K : ℝ, 0 ≤ K → (∀ i, ‖L i‖ ≤ K) → ∀ T : ℝ, 0 ≤ T → ∀ N : ℕ, 0 < N →
      ∃ w, Legal L .listed .free w ∧ elapsed w = T ∧
        ‖F 0 T - endpoint w‖ ≤ K^2 * T^2 * Real.exp (K*T) / N := by
  sorry

/-- Proposition 2.2, the three greatest lower bounds and equality of the two free values. -/
theorem finite_products :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c →
    let r := optimal L u c
    IsGLB (rates L u c) r ∧ IsGLB (wordRates L u c (fun X => ‖X‖)) r ∧
      IsGLB (wordRates L u c radius) r ∧
      (c = .free → optimal L .listed .free = optimal L .hull .free) := by
  sorry

/-- Proposition 2.2 applied to a single legal period. The spectral test concerns the
given word itself. The decay bound on a successful repetition holds from every s. -/
theorem period_test :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c → ∀ w, Legal L u c w → 0 < elapsed w →
      (GoodPeriod L u c w ↔ radius (endpoint w) < 1) ∧
      (∃ A, Admissible L u c A ∧ Repeats w A) ∧
      ∀ A, Admissible L u c A → Repeats w A →
        (Exponential A ↔ Uniform A) ∧
        ∀ F, Fundamental A F → growth F = Real.log (radius (endpoint w)) / elapsed w := by
  sorry

/-- Existence equivalences. No assertion that every successful signal is periodic or
has a uniform bound from arbitrary starting times. -/
theorem stability_equivalences :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Family m d) (u : Control) (c : Timing),
    ValidClock c →
      (Stable L u c ↔ ∃ A, Admissible L u c A ∧ Attractive A) ∧
      (Stable L u c ↔ ∃ A, Admissible L u c A ∧ Uniform A) ∧
      (Stable L u c ↔ optimal L u c < 0) ∧
      (Stable L u c ↔ ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ radius (endpoint w) < 1) ∧
      (Stable L u c ↔ ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ ‖endpoint w‖ < 1) ∧
      (Stable L u c ↔ ∃ w, GoodPeriod L u c w) := by
  sorry

/-- Corollary 2.3. Preserving the original number of holds in a certificate matters
even for k = 1. The power used by the norm test is internal to the verifier. -/
theorem positive_search :
  ∀ u c, ValidClock c → EffectiveClock c →
    REPred (language (switching u c)) ∧
    (∀ k, REPred (language (bounded u c k))) ∧
    ∀ (m d : ℕ), 0 < m → 0 < d → ∀ L : Table m d,
      (Stable (realize L) u c ↔ ∃ w, Certificate L u c w) ∧
      ∀ k, Pieces (realize L) u c k ↔ ∃ w, Certificate L u c w ∧ w.length ≤ k := by
  sorry

/-- Corollary 2.3, the effective rational threshold reduction in free time. -/
theorem free_shift :
  ∃ f : Bits × Bits → Bits, Computable f ∧
    ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (L : Table m d) (q : ℚ),
      f (ratCode q, encode L) = encode (shifted q L) ∧
      ∀ u, optimal (realize L) u .free < (q : ℝ) ↔ Stable (realize (shifted q L)) u .free := by
  sorry

end OpenLoop
end
