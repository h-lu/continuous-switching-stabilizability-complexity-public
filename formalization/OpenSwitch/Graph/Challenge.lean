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
# Theorem A and the symmetric comparison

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

/-- Proposition 3.1. Pointwise comparison for every measurable simplex signal and
every minimizer when h ≥ 0. The strict test has no sign condition on h. -/
theorem symmetric_comparison :
  ∀ (n : ℕ), 0 < n → ∀ (M : Mat n), Symmetric M →
    ∀ a b : ℝ, b ≤ a → 0 < b →
      let L := arrows M a b
      let h := minimumQ M
      (∃ p, Minimizer M p) ∧
      (Static L ↔ h < a*b) ∧
      (∀ u, Stable L u .free ↔ h < a*b) ∧
      (0 ≤ h → ∀ p, Minimizer M p →
        let B := arrow M a b p
        (∀ q : ℝ → Vec n, AEMeasurable q (volume.restrict (Ici 0)) →
          (∀ t : ℝ, 0 ≤ t → Simplex (q t)) → Compares (fun t => arrow M a b (q t)) B) ∧
        abscissa B = root a b h ∧ AttainedBy L B (root a b h) ∧
        ∀ u, optimal L u .free = root a b h) := by
  sorry

/-- Theorem A, the exact exponent, attainment by every maximum independent set and
the decision threshold. The boundary case is included in the comparison. -/
theorem theorem_A_rate :
  ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n →
    let L := realize (graphTable G j)
    let b : ℝ := graphB j
    let M := realMat (graphM G)
    minimumQ M = 1 / (alpha G : ℝ) ∧
    (Static L ↔ j ≤ alpha G) ∧
    (∀ u, optimal L u .free = graphRate G j ∧ (Stable L u .free ↔ j ≤ alpha G)) ∧
    ∀ S, Independent G S → S.card = alpha G →
      let p := massOn S
      let B := arrow M 1 b p
      Minimizer M p ∧ AttainedBy L B (graphRate G j) ∧
        (∀ u A, Admissible L u .free A → Compares A B) ∧
        (alpha G = j-1 → graphRate G j = 0 ∧ ∀ t : ℝ, 0 ≤ t →
          flow B t (Fin.last n) (Fin.last n) = (1 + b * Real.exp (-(1+b)*t))/(1+b)) := by
  sorry

/-- Theorem A on binary graph tables. Both encodings, NP membership and hardness
are conclusions. -/
theorem theorem_A_complexity :
  GraphConversion ∧
    ∀ u, NPComplete (onGraphs (fun _ _ _ => True)) (onGraphs (switching u .free)) := by
  sorry

/-- Corollary 3.2. Symmetric arrows allow arbitrary rational signs. -/
theorem symmetric_complexity :
  NPComplete (onArrows (fun _ _ _ => True)) (onArrows constantProblem) ∧
    ∀ u, NPComplete (onArrows (fun _ _ _ => True)) (onArrows (switching u .free)) := by
  sorry

/-- Corollary 3.3. Shortest by piece count, with the stated duration in every order. -/
theorem shortest_listed :
  ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n → j ≤ alpha G →
    let L := realize (graphTable G j)
    IsLeast {k | Pieces L .listed .free k} j ∧
      ∀ w : List (Fin n), w.Nodup → w.length = j → Independent G w.toFinset →
        GoodPeriod L .listed .free (graphPeriod G j w) := by
  sorry

/-- Proposition 3.4. The lower and upper constants may depend on the instance.
One locally finite listed signal attains the free bound on all time intervals. -/
theorem listed_dwell_cost :
  ∀ (n j : ℕ) (G : Graph n), Simple G → 2 ≤ j → j ≤ n → 2 ≤ alpha G →
    let L := realize (graphTable G j)
    let r := optimal L .listed .free
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      c*Δ^2 ≤ optimal L .listed (.dwell Δ) - r ∧
      optimal L .listed (.dwell Δ) - r ≤ C*Δ^2) ∧
    ∃ A F, ∃ K : ℝ, Admissible L .listed .free A ∧ Concatenated L .listed .free A ∧
      Fundamental A F ∧ 0 < K ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖F s t‖ ≤ K * Real.exp (r*(t-s)) := by
  sorry

end OpenLoop
end
