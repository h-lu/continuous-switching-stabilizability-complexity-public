module

public import OpenSwitch.Proofs.ReverseMean

/-!
Express the square and signed readouts by linear functionals on three symmetric coordinates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

abbrev ray (x : QVec 2) : QVec 3 :=
  ![(x 0^2+x 1^2)/2,(x 0^2-x 1^2)/2,x 0*x 1]

def functional (a b c : ℚ) : QVec 3 := ![a+c,a-c,2*b]
def quadratic (a b c : ℚ) (x : QVec 2) := a*x 0^2+2*b*x 0*x 1+c*x 1^2
def squaring (f : QVec 2) := functional (f 0^2) (f 0*f 1) (f 1^2)
def signed (δ b : ℚ) := functional 1 (-δ) b

theorem ray_start : ray startLine = storedStart := by
  ext i; fin_cases i <;> norm_num [ray,startLine,storedStart]

theorem ray_apply (M : RatMat 2) (x : QVec 2) :
    (actQ M).mulVec (ray x) = M.det⁻¹ • ray (M.mulVec x) := by
  rw [actQ,Matrix.smul_mulVec]
  congr 1
  ext i; fin_cases i <;>
    simp [ray,quad,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three] <;> ring

theorem functional_ray (a b c : ℚ) (x : QVec 2) :
    pairQ (functional a b c) (ray x) = quadratic a b c x := by
  simp [functional,ray,quadratic,pairQ,Fin.sum_univ_three]; ring

theorem square_ray (f x : QVec 2) : pairQ (squaring f) (ray x) = pairQ f x^2 := by
  rw [squaring,functional_ray]; simp [quadratic,pairQ,Fin.sum_univ_two]; ring

theorem signed_ray (δ b : ℚ) (x : QVec 2) :
    pairQ (signed δ b) (ray x) = x 0^2-2*δ*x 0*x 1+b*x 1^2 := by
  rw [signed,functional_ray,quadratic]; ring

theorem pair_right (a : ℚ) (f x : QVec d) : pairQ f (a • x) = a*pairQ f x := by
  change f ⬝ᵥ (a • x) = _
  rw [dotProduct_smul]; rfl

theorem pair_left (a : ℚ) (f x : QVec d) : pairQ (a • f) x = a*pairQ f x := by
  change (a • f) ⬝ᵥ x = _
  rw [smul_dotProduct]; rfl

abbrev atRoot (C : Circuit n h) (l : QVec 3) := Matrix.vecMul l (C.V C.root)
def output (C : Circuit n h) (u : QVec 5) (w : List (Fin h)) :=
  (C.V C.root * discrete (projections C) w).mulVec u

theorem eval_out (C : Circuit n h) (l : QVec 3) (u : QVec 5) (w : List (Fin h)) :
    evalQ (projections C) u (atRoot C l) w = pairQ l (output C u w) := by
  change Matrix.vecMul l _ ⬝ᵥ _ = l ⬝ᵥ _
  rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]; rfl

theorem eval_scaled (C : Circuit n h) (l : QVec 3) (u : QVec 5) (w : List (Fin h)) (a : ℚ) :
    evalQ (projections C) u (a • atRoot C l) w = a*pairQ l (output C u w) :=
  (pair_left a _ _).trans (congrArg (a * ·) (eval_out C l u w))

theorem square_eq (C : Circuit n h) (f : QVec 2) : squareRow C f = atRoot C (squaring f) := by
  rw [squareRow,atRoot,squaring,functional,mul_assoc]

theorem sign_zero_eq (C : Circuit n h) (δ : ℚ) :
    signs C δ false = atRoot C (signed δ 0) := by simp [signs,signed,functional,atRoot]
theorem sign_one_eq (C : Circuit n h) (δ : ℚ) :
    signs C δ true = (3*δ^2/4)⁻¹ • atRoot C (signed δ (3*δ^2/4)) := by
  simp [signs,signed,functional,atRoot]

theorem square_lower_real (f : QVec 2) (X : Vec 3) :
    ((f 0:ℝ)^2+(f 1:ℝ)^2)*leastValue X ≤ asReal (squaring f) ⬝ᵥ X := by
  let a : ℝ := f 0
  let b : ℝ := f 1
  let q := (a^2-b^2)*X 1+2*a*b*X 2
  have hh : q^2 ≤ ((a^2+b^2)*rad X)^2 := by
    rw [mul_pow,rad_sq]
    unfold q
    linear_combination sq_nonneg ((a^2-b^2)*X 2-2*a*b*X 1)
  have hp : 0 ≤ (a^2+b^2)*rad X := mul_nonneg (by positivity) (rad_nonneg X)
  have ht : -((a^2+b^2)*rad X) ≤ q := by nlinarith
  simp [dotProduct,Fin.sum_univ_three,squaring,functional,asReal]
  change (a^2+b^2)*(X 0-rad X) ≤ _ 
  unfold q a b at *
  linarith

theorem square_lower {f : QVec 2} (hf : f 1=1) (x : QVec 3) (hx : Lorentz (asReal x)) :
    leastValue (asReal x) ≤ (pairQ (squaring f) x:ℝ) := by
  rw [pair_real]
  exact (le_mul_of_one_le_left (lor_iff.mp hx)
    (show (1:ℝ) ≤ (f 0:ℝ)^2+(f 1:ℝ)^2 by rw [hf]; push_cast; nlinarith)).trans
    (square_lower_real _ _)

end PolyCircuit
end OpenLoop
end
