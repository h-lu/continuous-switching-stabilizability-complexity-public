module

public import OpenSwitch.Proofs.Coordinates
/-! Scalar damping and the unchanged neutral coordinate in auxiliary space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Lift

def inclusion (d : ℕ) : Vec d →L[ℝ] Vec (d+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Fin.cons 0 x
      map_add' := by
        intro x y; ext i; cases i using Fin.cases <;> simp
      map_smul' := by
        intro c x; ext i; cases i using Fin.cases <;> simp }

theorem cons_incl (s : ℝ) (x : Vec d) :
    (Fin.cons s x : Vec (d+1)) = inclusion d x + s • unit 0 := by
  change (Fin.cons s x : Vec (d+1)) = (Fin.cons 0 x : Vec (d+1)) + _
  ext i
  cases i using Fin.cases <;> simp [unit,Ne.symm (Fin.succ_ne_zero _)]

theorem aux_act {K : Type} [Field K] (A : Matrix (Fin d) (Fin d) K) (a s : K)
    (x : Fin d → K) :
    (auxiliary a A).mulVec (Fin.cons s x) = Fin.cons 0 ((A-a • 1).mulVec x) := by
  ext i
  cases i using Fin.cases <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem flow_action (a : ℝ) (A : Mat d) (s : ℝ) (x : Vec d) {t : ℝ} (ht : 0 ≤ t) :
    (flow (auxiliary a A) t).mulVec (Fin.cons s x) =
      Fin.cons s (Real.exp (-a*t) • (flow A t).mulVec x) := by
  let B := A - a • (1 : Mat d)
  let y (r : ℝ) := (flow B r).mulVec x
  let z (r : ℝ) : Vec (d+1) := Fin.cons s (y r)
  have he : z = fun r => inclusion d (y r) + s • unit 0 := funext fun r => cons_incl _ _
  have hd : ContDiff ℝ 1 y := (act x).contDiff.comp (flow_contDiff B)
  have hz : ContDiff ℝ 1 z := by rw [he]; exact ((inclusion d).contDiff.comp hd).add contDiff_const
  have hd' (r : ℝ) : HasDerivAt z ((auxiliary a A).mulVec (z r)) r := by
    have hy : HasDerivAt y (B.mulVec (y r)) r := by
      unfold y
      rw [Matrix.mulVec_mulVec]
      exact (act x).hasFDerivAt.comp_hasDerivAt r (flow_deriv B r)
    have h := ((inclusion d).hasFDerivAt.comp_hasDerivAt r hy).add_const (s • unit 0 : Vec (d+1))
    rw [show (auxiliary a A).mulVec (z r) = inclusion d (B.mulVec (y r)) from aux_act A a s (y r),he]
    exact h
  have h := flow_solution _ hz hd' ht
  have ht' : flow B t = Real.exp (-a*t) • flow A t := by
    rw [show B = A + (-a) • (1:Mat d) by simp [B,sub_eq_add_neg],flow_translate]
  unfold z y at h
  rw [flow_zero,Matrix.one_mulVec,ht',Matrix.smul_mulVec] at h
  exact h

variable {w : Word d} {L : Family m d} {a : ℕ} {c : Timing} {b : Control}

theorem endpoint_act (hw : Legal L b c w) (s : ℝ) (x : Vec d) (a : ℕ) :
    (endpoint (liftWord a w)).mulVec (Fin.cons s x) =
      Fin.cons s (Real.exp (-(a:ℝ)*elapsed w) • (endpoint w).mulVec x) := by
  induction w generalizing x with
  | nil => simp [liftWord]
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := legal_cons.mp hw
    rw [show liftWord a (p::w) = (p.1,auxiliary (a:ℝ) p.2)::liftWord a w from rfl,
      endpoint_cons,← Matrix.mulVec_mulVec]
    dsimp only
    rw [flow_action _ _ _ _ hp.1.1.le,ih hw,Matrix.mulVec_smul,smul_smul,← Real.exp_add,
      add_comm (-(a:ℝ)*elapsed w),← mul_add,elapsed_cons,endpoint_cons,Matrix.mulVec_mulVec]

theorem real_lift (η : ℚ) (x : QVec d) :
    asReal (liftedVector η x) = Fin.cons 1 ((η:ℝ) • asReal x) := by
  ext i
  cases i using Fin.cases <;> simp [asReal,liftedVector]

theorem gain_lift {L : Table m d} (hw : Legal (realize L) .listed .free w)
    (a : ℕ) (η : ℚ) (f v : QVec d) :
    gain (asReal (liftedVector η f)) (endpoint (liftWord a w)) (asReal (liftedVector η v)) =
      1 + (η:ℝ)^2 * Real.exp (-(a:ℝ)*elapsed w) *
        gain (asReal f) (endpoint w) (asReal v) := by
  rw [gain_dot,gain_dot,real_lift,real_lift,endpoint_act hw,Matrix.mulVec_smul]
  rw [dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_zero,one_mul]
  simp only [Fin.cons_succ]
  change 1 + ((η:ℝ) • asReal f) ⬝ᵥ (_ • ((η:ℝ) • _)) = _
  rw [smul_dotProduct,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

end Lift
end OpenLoop
end
