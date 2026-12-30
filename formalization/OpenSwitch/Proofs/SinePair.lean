module

public import OpenSwitch.Proofs.PositiveLift
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FinCases
/-! Physical coordinates and the exact response in the sine example. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Sine

def D := realMat sineD
def C := realMat sineC
def f := asReal sineF
def u := asReal sineU

theorem norm_pair : gain f 1 u = 1 := by
  norm_num [gain_one,dotProduct,f,u,asReal,sineU,sineF,Fin.sum_univ_succ]

theorem back_eq : C = back 1 u f := by
  rw [C,sineC,realMat_sub,realMat_one,back,one_smul]
  ext i j
  simp [realMat,outer,u,f,asReal]

theorem coord :
    basisChange 2 = !![1,1,0;1,0,1;1,-1,-1] ∧
    Lift.dual 2 = !![1/3,1/3,1/3;2/3,-1/3,-1/3;-1/3,2/3,-1/3] := by
  constructor
  · ext i j
    cases j using Fin.cases with
    | zero => rw [Lift.S_zero]; fin_cases i <;> rfl
    | succ j =>
      rw [Lift.S_succ]
      fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff,Fin.last]
  · ext i j
    cases i using Fin.cases with
    | zero => rw [Lift.dual_zero]; fin_cases j <;> norm_num [Lift.mean]
    | succ i =>
      rw [Lift.dual_succ]
      fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff,Lift.mean]

theorem C_rat : sineC = !![0,0,1/4;1/4,-1,1/16;0,0,-1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sineC,outer,sineU,sineF,Matrix.one_apply]

theorem physical :
    sinePair 0 = realMat (OpenLoop.physical sineD) ∧
    sinePair 1 = realMat (OpenLoop.physical sineC) := by
  rw [OpenLoop.physical,OpenLoop.physical,Lift.inv_eq,coord.1,coord.2,C_rat]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [sinePair,sineD,realMat,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]

theorem conjugate (i : Fin 2) :
    sinePair i = Lift.S 2 * sineAux i * Lift.T 2 := by
  fin_cases i
  · exact physical.1.trans (Lift.physical_eq _)
  · exact physical.2.trans (Lift.physical_eq _)

theorem strict (i : Fin 2) : StrictMetzler (sinePair i) := by
  intro j k hj
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [sinePair] at *

def path (t : ℝ) : Vec 3 :=
  ![1,Real.exp (-4*t) * Real.cos t / 4,Real.exp (-4*t) * Real.sin t / 4]

theorem path_deriv (t : ℝ) : HasDerivAt path (D.mulVec (path t)) t := by
  have he : HasDerivAt (fun r => Real.exp (-4*r)) (Real.exp (-4*t)*(-4)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-4)).exp
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> norm_num [path,D,sineD,realMat,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · exact hasDerivAt_const _ _
  · convert (he.fun_mul (Real.hasDerivAt_cos t)).div_const 4 using 1 <;>
      simp only [neg_mul]
    ring
  · convert (he.fun_mul (Real.hasDerivAt_sin t)).div_const 4 using 1 <;>
      simp only [neg_mul]
    ring

theorem response (t : ℝ) (ht : 0 ≤ t) :
    gain f (flow D t) u = 1 + Real.exp (-4*t) * Real.sin t / 16 := by
  have hd : ContDiff ℝ 1 path := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [path] <;> fun_prop
  have h₀ : path 0 = u := by
    ext i
    fin_cases i <;> norm_num [path,u,sineU,asReal]
  have h := flow_solution D hd path_deriv ht
  rw [h₀] at h
  rw [gain_dot,h]
  norm_num [dotProduct,path,f,asReal,sineF,Fin.sum_univ_succ]
  ring

theorem sample (q : ℕ) : gain f (flow D (q*Real.pi)) u = 1 := by
  rw [response _ (by positivity),Real.sin_nat_mul_pi]
  ring


end Sine
end OpenLoop
end
